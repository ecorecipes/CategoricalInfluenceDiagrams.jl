using Dates: DateTime

@testset "Provenance history and derivation card" begin
    @testset "IDEvent equality and hash ignore wall-clock time" begin
        t1 = DateTime(2026, 1, 1, 12, 0, 0)
        t2 = DateTime(2026, 11, 29, 18, 30, 0)
        e1 = IDEvent(
            :compose, :composite, [:Weather, :Forecast];
            witness = (variables = 3, mechanisms = 2, decisions = 1, utilities = 1),
            note = "serial join", time = t1
        )
        e2 = IDEvent(
            :compose, :composite, [:Weather, :Forecast];
            witness = (variables = 3, mechanisms = 2, decisions = 1, utilities = 1),
            note = "serial join", time = t2
        )
        e3 = IDEvent(
            :compose, :composite, [:Weather, :Forecast],
            (variables = 3, mechanisms = 2, decisions = 1, utilities = 1), "serial join",
            t2
        )
        @test e1 == e2 == e3
        @test hash(e1) == hash(e2) == hash(e3)
        @test e1.time == t1 && e2.time == t2
        @test e1 != IDEvent(
            :glue, :composite, [:Weather, :Forecast];
            witness = e1.witness, note = e1.note, time = t1
        )
        @test e1 != IDEvent(
            :compose, :other, [:Weather, :Forecast];
            witness = e1.witness, note = e1.note, time = t1
        )
        @test e1 != IDEvent(
            :compose, :composite, [:Weather];
            witness = e1.witness, note = e1.note, time = t1
        )
        @test e1 != IDEvent(
            :compose, :composite, [:Weather, :Forecast];
            witness = nothing, note = e1.note, time = t1
        )
        @test e1 != IDEvent(
            :compose, :composite, [:Weather, :Forecast];
            witness = e1.witness, note = "other", time = t1
        )
        @test occursin("IDEvent(:compose, :composite", sprint(show, e1))
        @test occursin("serial join", sprint(show, e1))
    end

    @testset "history shares BayesianNetworks.history binding" begin
        @test CategoricalInfluenceDiagrams.history === BayesianNetworks.history
        @test :history in names(CategoricalInfluenceDiagrams)
        @test :IDEvent in names(CategoricalInfluenceDiagrams)
        @test :derivation_card in names(CategoricalInfluenceDiagrams)
    end

    A = umbrella_chance()
    B = umbrella_decision()

    @testset "Open and embed events" begin
        @test length(history(A)) == 1
        @test history(A)[1].kind === :open
        @test history(A)[1].target === :diagram
        @test history(A)[1].inputs == Symbol[]
        @test history(A)[1].witness.variables == 2
        @test history(A)[1].witness.mechanisms == 2
        @test history(A)[1].witness.outputs == [:Weather, :Forecast]
        @test history(A)[1].witness.observed_outputs == [:Forecast]

        @test length(history(B)) == 1
        @test history(B)[1].kind === :open
        @test history(B)[1].inputs == [:Weather, :Forecast]
        @test history(B)[1].witness.decisions == 1
        @test history(B)[1].witness.utilities == 1
        @test history(B)[1].witness.observed_inputs == [:Forecast]

        bn = bayesnet(
            :Climate => [:dry, :wet], :Soil => [:low, :high];
            mechanisms = [:Soil => :Climate], closed = false
        )
        obn = Open(bn; inputs = [:Climate], outputs = [:Soil])
        emb1 = OpenInfluenceDiagram(obn)
        emb2 = Open(obn)
        @test emb1 == emb2
        @test length(history(emb1)) == 1
        @test history(emb1)[1].kind === :embed
        @test history(emb1)[1].inputs == [:Climate]
        @test history(emb1)[1].witness.outputs == [:Soil]
        @test history(emb2)[1] == history(emb1)[1]
        @test OpenInfluenceDiagram(OpenBayesNet(emb1)) == emb1

        I = id(codom(A))
        @test length(history(I)) == 1
        @test history(I)[1].kind === :id
        @test history(I)[1].inputs == [:Weather, :Forecast]
    end

    @testset "compose, glue, otimes and oapply events" begin
        C = compose(A, B)
        @test [e.kind for e in history(C)] == [:open, :open, :compose]
        ev_c = last(history(C))
        @test ev_c.inputs == [:Weather, :Forecast]
        @test ev_c.witness.shared == [:Weather, :Forecast]
        @test ev_c.witness.variables == 3
        @test ev_c.witness.mechanisms == 2
        @test ev_c.witness.decisions == 1
        @test ev_c.witness.utilities == 1
        # Operands remain untouched.
        @test length(history(A)) == 1 && length(history(B)) == 1
        # Returned history vector is a copy (immutable provenance).
        h = history(C)
        push!(h, IDEvent(:open, :fake))
        @test length(history(C)) == 3

        G = glue(A, B; along = [:Weather => :Weather, :Forecast => :Forecast])
        @test [e.kind for e in history(G)] == [:open, :open, :glue]
        ev_g = last(history(G))
        @test ev_g.inputs == [:Weather, :Forecast]
        @test ev_g.witness.along == [:Weather => :Weather, :Forecast => :Forecast]
        @test ev_g.witness.variables == 3 && ev_g.witness.decisions == 1

        # Glue with rename still merges original histories.
        renamed = rename_variable(umbrella_decision_diagram(), :Forecast => :Signal)
        Br = Open(renamed; inputs = [:Weather, :Signal], observed = [:Signal])
        Gr = glue(A, Br; along = [:Weather => :Weather, :Forecast => :Signal])
        @test [e.kind for e in history(Gr)] == [:open, :open, :glue]
        @test last(history(Gr)).witness.along ==
            [:Weather => :Weather, :Forecast => :Signal]

        T = otimes(A, B)
        @test [e.kind for e in history(T)] == [:open, :open, :otimes]
        ev_t = last(history(T))
        @test ev_t.inputs == [:Weather, :Forecast]
        @test ev_t.witness.variables == 5
        @test ev_t.witness.decisions == 1
        @test ev_t.witness.utilities == 1

        uwd = @relation () begin
            chance(weather, forecast)
            decide(weather, forecast)
        end
        O = oapply(uwd, [A, B])
        @test [e.kind for e in history(O)] == [:open, :open, :oapply]
        ev_o = last(history(O))
        @test ev_o.inputs == [:chance, :decide]
        @test ev_o.witness.boxes == [:chance, :decide]
        @test ev_o.witness.junctions == 2
        @test ev_o.witness.variables == 3
        Od = oapply(uwd, Dict(:chance => A, :decide => B))
        @test history(Od) == history(O)
    end

    @testset "mathematical equality ignores provenance history" begin
        C = compose(A, B)
        G = glue(A, B; along = [:Weather => :Weather, :Forecast => :Forecast])
        @test history(C) != history(G)
        @test C == G
        @test hash(C) == hash(G)

        # Bare constructor has empty history, yet compares equal to `Open(...)`.
        bare = OpenInfluenceDiagram(
            structured_cospan(B), input_observability(B),
            output_observability(B)
        )
        @test isempty(history(bare))
        @test bare == B && hash(bare) == hash(B)

        # Associativity: different bracketing histories, same mathematical diagram.
        I = id(codom(A))
        left_assoc = compose(compose(A, I), B)
        right_assoc = compose(A, compose(I, B))
        @test [e.kind for e in history(left_assoc)] ==
            [:open, :id, :compose, :open, :compose]
        @test [e.kind for e in history(right_assoc)] ==
            [:open, :id, :open, :compose, :compose]
        @test history(left_assoc) != history(right_assoc)
        @test left_assoc == right_assoc
    end

    @testset "derivation_card" begin
        C = compose(A, B)
        card = derivation_card(C; title = "Umbrella composite")
        @test occursin("# Derivation card: Umbrella composite", card)
        @test occursin("## Structure", card)
        @test occursin("## Interfaces and observability", card)
        @test occursin("## Derivation history", card)
        @test occursin("`compose`", card)
        @test occursin("`open`", card)
        @test occursin("`Umbrella`", card)

        card_b = derivation_card(B)
        @test occursin("`Weather`", card_b)
        @test occursin("`Forecast`", card_b)
        @test occursin("`observed`", card_b)
        @test occursin("`hidden`", card_b)

        bare = OpenInfluenceDiagram(
            structured_cospan(B), input_observability(B),
            output_observability(B)
        )
        @test occursin("*No recorded events.*", derivation_card(bare))
    end
end
