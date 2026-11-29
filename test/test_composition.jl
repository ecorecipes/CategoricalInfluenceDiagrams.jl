# The SPEC section 46 grazing diagram (`InfluenceDiagrams.reference_grazing_diagram`) split
# at two boundaries. In the first the management component holds the decision and exports
# the state the habitat component needs, all hidden. In the second the decision sits
# downstream and reads the forecast and the current vegetation through observed inputs.
const GRAZING_STATES = (:Climate => [:dry, :normal, :wet],
                        :ClimateForecast => [:dry, :normal, :wet],
                        :SoilMoisture => [:low, :medium, :high],
                        :CurrentVegetation => [:sparse, :moderate, :dense],
                        :GrazingManagement => [:exclude, :reduce, :maintain],
                        :GrazingPressure => [:low, :high],
                        :Vegetation => [:sparse, :moderate, :dense],
                        :HabitatQuality => [:poor, :good],
                        :Occupancy => [:absent, :present],
                        :Biodiversity => [:low, :high])

grazing_states(names...) = [n => Dict(GRAZING_STATES)[n] for n in names]

function grazing_management()
    id = influence_diagram(grazing_states(:Climate, :ClimateForecast, :SoilMoisture,
                                          :CurrentVegetation, :GrazingManagement,
                                          :GrazingPressure)...;
                           mechanisms=[:Climate => (), :ClimateForecast => :Climate,
                                       :SoilMoisture => :Climate, :CurrentVegetation => (),
                                       :GrazingPressure => :GrazingManagement],
                           decisions=[:GrazingManagement => (:ClimateForecast,
                                                             :CurrentVegetation)],
                           utilities=[:ManagementCost => :GrazingManagement], closed=false)
    return Open(id; outputs=[:SoilMoisture, :GrazingPressure, :CurrentVegetation])
end

function grazing_habitat()
    id = influence_diagram(grazing_states(:SoilMoisture, :GrazingPressure,
                                          :CurrentVegetation, :Vegetation, :HabitatQuality,
                                          :Occupancy, :Biodiversity)...;
                           mechanisms=[:Vegetation => (:SoilMoisture, :GrazingPressure,
                                                       :CurrentVegetation),
                                       :HabitatQuality => :Vegetation,
                                       :Occupancy => :HabitatQuality,
                                       :Biodiversity => :Occupancy],
                           utilities=[:ConservationBenefit => :Biodiversity], closed=false)
    return Open(id; inputs=[:SoilMoisture, :GrazingPressure, :CurrentVegetation])
end

function grazing_environment(; observed=[:ClimateForecast, :CurrentVegetation])
    id = influence_diagram(grazing_states(:Climate, :ClimateForecast, :SoilMoisture,
                                          :CurrentVegetation)...;
                           mechanisms=[:Climate => (), :ClimateForecast => :Climate,
                                       :SoilMoisture => :Climate, :CurrentVegetation => ()],
                           closed=false)
    return Open(id; outputs=[:ClimateForecast, :SoilMoisture, :CurrentVegetation],
                observed=observed)
end

function grazing_decision(; observed=[:ClimateForecast, :CurrentVegetation])
    id = influence_diagram(grazing_states(:ClimateForecast, :SoilMoisture,
                                          :CurrentVegetation, :GrazingManagement,
                                          :GrazingPressure, :Vegetation, :HabitatQuality,
                                          :Occupancy, :Biodiversity)...;
                           mechanisms=[:GrazingPressure => :GrazingManagement,
                                       :Vegetation => (:SoilMoisture, :GrazingPressure,
                                                       :CurrentVegetation),
                                       :HabitatQuality => :Vegetation,
                                       :Occupancy => :HabitatQuality,
                                       :Biodiversity => :Occupancy],
                           decisions=[:GrazingManagement => (:ClimateForecast,
                                                             :CurrentVegetation)],
                           utilities=[:ConservationBenefit => :Biodiversity,
                                      :ManagementCost => :GrazingManagement],
                           closed=false)
    return Open(id; inputs=[:ClimateForecast, :SoilMoisture, :CurrentVegetation],
                observed=observed)
end

# `InfluenceDiagrams.two_stage_diagram` (test, then drill) split after the test: the first
# component holds the test decision and the test result; the second the drilling decision,
# which reads the test and its result through observed inputs.
function two_stage_test(; observed=[:Test, :Result])
    id = influence_diagram(:Oil => [:dry, :wet], :Test => [:test, :skip],
                           :Result => [:pos, :neg, :none];
                           mechanisms=[:Oil => (), :Result => (:Oil, :Test)],
                           decisions=[:Test => Symbol[]], utilities=[:TestCost => :Test],
                           closed=false)
    return Open(id; outputs=[:Oil, :Test, :Result], observed=observed)
end

function two_stage_drill(; information=(:Test, :Result), observed=[:Test, :Result])
    id = influence_diagram(:Oil => [:dry, :wet], :Test => [:test, :skip],
                           :Result => [:pos, :neg, :none], :Drill => [:drill, :dont];
                           decisions=[:Drill => information],
                           utilities=[:Payoff => (:Oil, :Drill)], closed=false)
    return Open(id; inputs=[:Oil, :Test, :Result], observed=observed)
end

# A component that forgets inside itself: `Review` reads the result, so a path runs from the
# test decision's action to it and the test precedes it, yet it never learns what the test
# decision did. Used to check that rule 6 excuses a component's own forgetting and still
# reports forgetting that composition introduces.
function two_stage_limited(; observed=[:Test, :Result])
    id = influence_diagram(:Oil => [:dry, :wet], :Test => [:test, :skip],
                           :Result => [:pos, :neg, :none], :Review => [:yes, :no];
                           mechanisms=[:Oil => (), :Result => (:Oil, :Test)],
                           decisions=[:Test => Symbol[], :Review => (:Result,)],
                           utilities=[:TestCost => :Test, :ReviewCost => :Review],
                           closed=false)
    return Open(id; outputs=[:Oil, :Test, :Result], observed=observed)
end

@testset "Composition" begin
    A = umbrella_chance()
    B = umbrella_decision()

    @testset "compose: the umbrella split and composed back" begin
        C = compose(A, B)
        @test C isa OpenInfluenceDiagram && isvalid(C)
        @test inputs(C) == outputs(C) == Symbol[]
        @test is_isomorphic(apex(C), umbrella_diagram())
        @test A ⋅ B == C
        # The composite is an ordinary closed diagram: the existing solvers apply.
        @test isvalid(apex(C); closed=true)
        # The operands are left alone.
        @test A == umbrella_chance() && B == umbrella_decision()
    end

    @testset "compose: interface mismatches" begin
        e = try
            compose(umbrella_chance(; observed=Symbol[]), B)
        catch err
            err
        end
        @test e == ObservabilityMismatchError(:Forecast, 2, :hidden, :observed,
                                              "compose: outputs(A) vs inputs(B)")
        @test occursin(":Forecast", sprint(showerror, e))
        other = Open(umbrella_chance_diagram(); outputs=[:Forecast, :Weather])
        @test_throws InterfaceMismatchError compose(other, B)
        # Operands are validated first.
        @test_throws DiagramInterfaceError compose(A,
                                                   umbrella_decision(; observed=Symbol[],
                                                                     validate=false))
    end

    @testset "compose with an identity" begin
        I = id(codom(A))
        @test is_isomorphic(apex(compose(A, I)), apex(A))
        @test codom(compose(A, I)) == codom(A)
        @test is_isomorphic(apex(compose(id(dom(B)), B)), apex(B))
    end

    @testset "glue" begin
        G = glue(A, B; along=[:Weather => :Weather, :Forecast => :Forecast])
        @test isvalid(G) && is_isomorphic(apex(G), umbrella_diagram())
        # Gluing only the forecast leaves two variables named `Weather`, which the name-safe
        # `glue` refuses, as for open networks; with the decision component's weather renamed
        # it leaves one input and one output.
        @test_throws DuplicateNameError glue(A, B; along=[:Forecast => :Forecast])
        Bw = Open(rename_variable(umbrella_decision_diagram(), :Weather => :Season);
                  inputs=[:Season, :Forecast], observed=[:Forecast])
        H = glue(A, Bw; along=[:Forecast => :Forecast])
        @test isvalid(H)
        @test inputs(H) == [:Season] && input_observability(H) == [:hidden]
        @test outputs(H) == [:Weather] && output_observability(H) == [:hidden]
        e = try
            glue(umbrella_chance(; observed=Symbol[]), B;
                 along=[:Forecast => :Forecast])
        catch err
            err
        end
        @test e isa ObservabilityMismatchError && e.variable == :Forecast &&
              e.left == :hidden && e.right == :observed
        @test_throws InterfaceMismatchError glue(A, B; along=[:Nope => :Forecast])
        @test_throws InterfaceMismatchError glue(A, B; along=[:Weather => :Forecast])
        # A rename: the glued variable keeps its name in A.
        renamed = rename_variable(umbrella_decision_diagram(), :Forecast => :Signal)
        Br = Open(renamed; inputs=[:Weather, :Signal], observed=[:Signal])
        Gr = glue(A, Br; along=[:Weather => :Weather, :Forecast => :Signal])
        @test is_isomorphic(apex(Gr), umbrella_diagram())
        # The new name may not be taken in B: here the action is called `Forecast`.
        clash = rename_variable(renamed, :Umbrella => :Forecast)
        Bc = Open(clash; inputs=[:Weather, :Signal], observed=[:Signal])
        @test_throws NameClashError glue(A, Bc; along=[:Forecast => :Signal])
    end

    @testset "otimes" begin
        T = A ⊗ B
        @test T == otimes(A, B) && isvalid(T)
        @test inputs(T) == [:Weather, :Forecast]
        @test outputs(T) == [:Weather, :Forecast]
        @test input_observability(T) == [:hidden, :observed]
        @test output_observability(T) == [:hidden, :observed]
        @test dom(T) == dom(A) ⊗ dom(B) && codom(T) == codom(A) ⊗ codom(B)
        # Two decisions side by side owe each other nothing (rule 6 holds).
        BB = otimes(B, B)
        @test nparts(apex(BB), :Decision) == 2 && isvalid(BB)
    end

    @testset "oapply" begin
        uwd = @relation () begin
            chance(weather, forecast)
            decide(weather, forecast)
        end
        O = oapply(uwd, [A, B])
        @test isvalid(O) && is_isomorphic(apex(O), umbrella_diagram())
        @test oapply(uwd, Dict(:chance => A, :decide => B)) == O
        open_uwd = @relation (forecast,) begin
            chance(weather, forecast)
            decide(weather, forecast)
        end
        Of = oapply(open_uwd, [A, B])
        @test outputs(Of) == [:Forecast] && output_observability(Of) == [:observed]
        e = try
            oapply(uwd, [umbrella_chance(; observed=Symbol[]), B])
        catch err
            err
        end
        @test e isa ObservabilityMismatchError && e.variable == :Forecast
        @test_throws ArgumentError oapply(uwd, [A])
        @test_throws ArgumentError oapply(uwd, Dict(:chance => A))
        # A junction that receives two generated variables breaks rule 1.
        twice = @relation () begin
            chance(weather, forecast)
            again(weather, forecast)
        end
        @test_throws DuplicateGeneratorError oapply(twice, [A, A])

        # Pass-through diagrams and `id(X)`: exogenous variables wired to input-side and
        # output-side outer ports appear once in inputs and in outputs, preserving flags.
        Xob = OpenInfluenceDiagramOb(input_space(B), [:hidden, :observed])
        IX = id(Xob)
        uwd_id = @relation (w_in, f_in, w_out, f_out) begin
            pass(w_in, f_in, w_out, f_out)
        end
        Rid = oapply(uwd_id, [IX])
        @test isvalid(Rid)
        @test inputs(Rid) == [:Weather, :Forecast] && outputs(Rid) == [:Weather, :Forecast]
        @test input_observability(Rid) == [:hidden, :observed]
        @test output_observability(Rid) == [:hidden, :observed]
        # Reversed outer port order and shared junction on a single-variable identity.
        X1 = OpenInfluenceDiagramOb(begin
                                        vs = VariableSpace()
                                        add_variable!(vs, :X; states=[:a, :b])
                                        vs
                                    end, [:observed])
        I1 = id(X1)
        uwd_rev = @relation (x_out, x_in) begin
            pass(x_in, x_out)
        end
        Rrev = oapply(uwd_rev, [I1])
        @test isvalid(Rrev) && inputs(Rrev) == [:X] && outputs(Rrev) == [:X]
        @test input_observability(Rrev) == [:observed] &&
              output_observability(Rrev) == [:observed]
        uwd_same = @relation (x, x) begin
            pass(x, x)
        end
        Rsame = oapply(uwd_same, [I1])
        @test isvalid(Rsame) && inputs(Rsame) == [:X] && outputs(Rsame) == [:X]
        # Pass-through reveal component keeps :hidden on input and :observed on output.
        rev_comp = Open(influence_diagram(:X => [:a, :b]; closed=false); inputs=[:X],
                        outputs=[:X], observed=(outputs=[:X],))
        uwd_reveal = @relation (x_in, x_out) begin
            r(x_in, x_out)
        end
        Rrev_comp = oapply(uwd_reveal, [rev_comp])
        @test isvalid(Rrev_comp) && inputs(Rrev_comp) == [:X] && outputs(Rrev_comp) == [:X]
        @test input_observability(Rrev_comp) == [:hidden]
        @test output_observability(Rrev_comp) == [:observed]
    end

    @testset "rule 5 across a boundary" begin
        # A decision that reads Z, and a mechanism Z <- D in another component: wired
        # together the information arc runs from the decision's own consequence.
        dec = Open(influence_diagram(:Z => [:a, :b], :D => [:yes, :no];
                                     decisions=[:D => :Z], closed=false);
                   inputs=[:Z], outputs=[:D], observed=[:Z])
        mech = Open(influence_diagram(:D => [:yes, :no], :Z => [:a, :b];
                                      mechanisms=[:Z => :D], closed=false);
                    inputs=[:D], outputs=[:Z], observed=[:Z])
        loop = @relation () begin
            decide(z, d)
            respond(d, z)
        end
        e = try
            oapply(loop, [dec, mech])
        catch err
            err
        end
        @test e isa InvalidInformationSetError && e.decision == :D &&
              e.reason == :downstream
        # A causal loop is a cycle of the network part.
        f = Open(influence_diagram(:X => [:a, :b], :Y => [:c, :d]; mechanisms=[:Y => :X],
                                   closed=false); inputs=[:X], outputs=[:Y])
        g = Open(influence_diagram(:Y => [:c, :d], :X => [:a, :b]; mechanisms=[:X => :Y],
                                   closed=false); inputs=[:Y], outputs=[:X])
        cyc = @relation () begin
            f(x, y)
            g(y, x)
        end
        @test_throws CyclicBayesNetError oapply(cyc, [f, g])
    end

    @testset "rule 6: composition introduces no forgetting" begin
        P, Q = two_stage_test(), two_stage_drill()
        C = compose(P, Q)
        @test isvalid(C) && is_isomorphic(apex(C), two_stage_diagram())
        @test is_no_forgetting(apex(C))
        # The drilling decision forgets the test: both components have no-forgetting, but
        # the composite does not.
        forgetful = two_stage_drill(; information=(:Result,))
        e = try
            compose(P, forgetful)
        catch err
            err
        end
        @test e == NoForgettingError(:Drill, :Test, :Test)
        msg = sprint(showerror, e)
        @test occursin(":Drill", msg) && occursin(":Test -> :Drill", msg)
        @test_throws NoForgettingError glue(P, forgetful;
                                            along=[:Oil => :Oil, :Test => :Test,
                                                   :Result => :Result])
        wire = @relation () begin
            test(oil, t, result)
            drill(oil, t, result)
        end
        @test_throws NoForgettingError oapply(wire, [P, forgetful])

        # A component may be a limited-memory diagram in its own right. `two_stage_limited`
        # forgets inside itself: `Review` comes after `Test` and does not know it. That is
        # the modeller's choice, so rule 6 excuses it and the composite is accepted even
        # though `_forgetting` of the composite is not empty.
        L = two_stage_limited()
        @test !is_no_forgetting(apex(L))
        @test isvalid(compose(L, two_stage_drill()))
        # But composition is still answerable for what it introduces. Before this check
        # looked at the excused violations rather than returning early, a forgetting
        # component switched rule 6 off for the whole composite, and this compose silently
        # produced a diagram whose drilling decision ignores the test.
        e = try
            compose(L, forgetful)
        catch err
            err
        end
        @test e == NoForgettingError(:Drill, :Test, :Test)
        @test isvalid(compose(L, forgetful; no_forgetting=false))
        # Opting out gives the limited-memory composite, which InfluenceDiagrams reports.
        L = compose(P, forgetful; no_forgetting=false)
        @test isvalid(L) && no_forgetting_arcs(apex(L)) == [:Drill => :Test]
        @test oapply(wire, [P, forgetful]; no_forgetting=false) isa OpenInfluenceDiagram
        # Hiding the test at the boundary takes the information away: the drilling
        # decision may no longer read it (rule 3), so the forgetting cannot be repaired
        # downstream.
        @test_throws DiagramInterfaceError two_stage_drill(; observed=[:Result])
        # A component that already forgets is not owed no-forgetting by the composite.
        lim = Open(syntax(without_information(two_stage_model(), :Drill, :Test)))
        @test !is_no_forgetting(apex(lim))
        @test isvalid(compose(lim, id(munit(OpenInfluenceDiagramOb))))

        # Rule-6 regression 1: `glue` renaming an input involved in B's inherited forgetting
        # must still recognise that violation as inherited (using B′ and cocone legs).
        gen_sig = Open(influence_diagram(:Signal => [:a, :b]; mechanisms=[:Signal => ()]);
                       outputs=[:Signal], observed=[:Signal])
        b_lim = influence_diagram(:Obs => [:a, :b], :D1 => [:x, :y], :D2 => [:x, :y];
                                  decisions=[:D1 => :Obs, :D2 => :D1], closed=false)
        B_lim = Open(b_lim; inputs=[:Obs], observed=[:Obs])
        @test !is_no_forgetting(apex(B_lim))
        G_ren = glue(gen_sig, B_lim; along=[:Signal => :Obs])
        @test isvalid(G_ren)

        # Rule-6 regression 2: parallel earlier decisions reading the same variable X must
        # both be recorded by `_forgetting` (no early `push!(have, v)` masking).
        # 2a: inherited forgetting from internal D1 must not mask new cross-component
        # forgetting from upstream D0 in A.
        a_par = influence_diagram(:X => [:a, :b], :D0 => [:x, :y];
                                  mechanisms=[:X => ()], decisions=[:D0 => :X])
        A_par = Open(a_par; outputs=[:X, :D0], observed=[:X, :D0])
        b_par = influence_diagram(:X => [:a, :b], :D0 => [:x, :y], :D1 => [:x, :y],
                                  :D2 => [:x, :y];
                                  decisions=[:D1 => :X, :D2 => (:D1, :D0)], closed=false)
        B_par = Open(b_par; inputs=[:X, :D0], observed=[:X, :D0])
        e_par = try
            compose(A_par, B_par)
        catch err
            err
        end
        @test e_par == NoForgettingError(:D2, :X, :D0)
        # 2b: when both parallel earlier decisions D0 and D1 are internal to one component,
        # both witnesses are reported and survive composition / tensoring regardless of order.
        both_int = influence_diagram(:X => [:a, :b], :D0 => [:x, :y], :D1 => [:x, :y],
                                     :D2 => [:x, :y];
                                     mechanisms=[:X => ()],
                                     decisions=[:D0 => :X, :D1 => :X, :D2 => (:D0, :D1)])
        @test Set(CID._forgetting(both_int)) ==
              Set([NoForgettingError(:D2, :X, :D0), NoForgettingError(:D2, :X, :D1)])
        L_par = Open(both_int; outputs=[:X], observed=[:X])
        @test isvalid(otimes(L_par, L_par))

        # Rule-6 regression 3: duplicate names in `oapply` must not excuse a brand-new
        # cross-component forgetting violation via bare Symbol-triple matching.
        a_dup = influence_diagram(:X => [:a, :b], :D1 => [:x, :y], :D2 => [:x, :y];
                                  mechanisms=[:X => ()],
                                  decisions=[:D1 => :X, :D2 => :D1])
        A_dup = Open(a_dup; outputs=[:X, :D1], observed=[:X, :D1])
        b_dup = influence_diagram(:X => [:a, :b], :D1 => [:x, :y], :D2 => [:x, :y];
                                  decisions=[:D2 => :D1], closed=false)
        B_dup = Open(b_dup; inputs=[:X, :D1], observed=[:X, :D1])
        uwd_dup = @relation () begin
            left(x, d1)
            right(x, d1)
        end
        e_dup = try
            oapply(uwd_dup, [A_dup, B_dup])
        catch err
            err
        end
        @test e_dup == NoForgettingError(:D2, :X, :D1)
    end

    @testset "rule 3 survives gluing an unvalidated operand" begin
        # The decision reads a hidden input; built with `validate = false`, it would pass on
        # a composite that turns the input into an internal variable, so `glue` and
        # `oapply` validate their operands as `compose` does.
        hidden = umbrella_chance(; observed=Symbol[])
        bad = umbrella_decision(; observed=Symbol[], validate=false)
        @test !isvalid(bad)
        is_rule3(e) = e isa DiagramInterfaceError && e.rule == 3 && e.variable == :Forecast
        e = try
            glue(hidden, bad; along=[:Weather => :Weather, :Forecast => :Forecast])
        catch err
            err
        end
        @test is_rule3(e)
        uwd = @relation () begin
            chance(weather, forecast)
            decide(weather, forecast)
        end
        e = try
            oapply(uwd, [hidden, bad])
        catch err
            err
        end
        @test is_rule3(e)
        # `validate = false` remains the deliberate way around every check.
        @test oapply(uwd, [hidden, bad]; validate=false) isa OpenInfluenceDiagram
    end

    @testset "per-foot flags on a pass-through variable" begin
        # A relay that passes the oil, the test and its result through unchanged, with its
        # own flags on each foot.
        relay_diagram = influence_diagram(:Oil => [:dry, :wet], :Test => [:test, :skip],
                                          :Result => [:pos, :neg, :none]; closed=false)
        relay(observed) = Open(relay_diagram; inputs=[:Oil, :Test, :Result],
                               outputs=[:Oil, :Test, :Result], observed=observed)
        P = two_stage_test()

        # Forgetting: the test is observed on the input foot and hidden on the output foot.
        forget = relay((inputs=[:Test, :Result], outputs=[:Result]))
        @test input_observability(forget) == [:hidden, :observed, :observed]
        @test output_observability(forget) == [:hidden, :hidden, :observed]
        PF = compose(P, forget)
        @test output_observability(PF) == [:hidden, :hidden, :observed]
        # The drilling decision downstream needs the test. Taking it observed does not match
        # the boundary; taking it hidden, it may not read it (rule 3).
        @test_throws ObservabilityMismatchError compose(PF, two_stage_drill())
        e = try
            two_stage_drill(; observed=[:Result])
        catch err
            err
        end
        @test e == DiagramInterfaceError(3, :Test, :Drill, :hidden_input)
        unchecked = Open(apex(two_stage_drill()); inputs=[:Oil, :Test, :Result],
                         observed=[:Result], validate=false)
        @test_throws DiagramInterfaceError compose(PF, unchecked)
        # Without the test, the drilling decision forgets what the test decision did
        # (rule 6), however the pieces are bracketed.
        blind = two_stage_drill(; information=(:Result,), observed=[:Result])
        e = try
            compose(PF, blind)
        catch err
            err
        end
        @test e == NoForgettingError(:Drill, :Test, :Test)
        @test_throws NoForgettingError compose(P, compose(forget, blind))
        @test isvalid(compose(PF, blind; no_forgetting=false))

        # Revealing: the test is hidden on the input foot and observed on the output foot.
        reveal = relay((inputs=[:Result], outputs=[:Test, :Result]))
        @test input_observability(reveal) == [:hidden, :hidden, :observed]
        @test output_observability(reveal) == [:hidden, :observed, :observed]
        Ph = two_stage_test(; observed=[:Result])
        C_left = compose(compose(Ph, reveal), two_stage_drill())
        @test isvalid(C_left) && is_isomorphic(apex(C_left), two_stage_diagram())
        # Strict associativity (Q14): composing `reveal` with `two_stage_drill()` first
        # records the revealed read so both bracketings succeed with identical structure
        # and semantics.
        RB = compose(reveal, two_stage_drill())
        @test isvalid(RB)
        @test input_observability(RB) == [:hidden, :hidden, :observed]
        @test !isempty(RB.revealed_reads)
        C_right = compose(Ph, RB)
        @test isvalid(C_right) && is_isomorphic(apex(C_right), two_stage_diagram())
        @test is_isomorphic(apex(C_left), apex(C_right))
        @test inputs(C_left) == inputs(C_right) && outputs(C_left) == outputs(C_right)
        @test input_observability(C_left) == input_observability(C_right)
        @test output_observability(C_left) == output_observability(C_right)
        @test isempty(C_left.revealed_reads) && isempty(C_right.revealed_reads)
        C = C_left
        # `glue` also preserves revealed reads cleanly.
        RB_glue = glue(reveal, two_stage_drill();
                       along=[:Oil => :Oil, :Test => :Test, :Result => :Result])
        @test isvalid(RB_glue) && !isempty(RB_glue.revealed_reads)
        G_right = glue(Ph, RB_glue;
                       along=[:Oil => :Oil, :Test => :Test, :Result => :Result])
        @test isvalid(G_right) && is_isomorphic(apex(G_right), apex(C))
        # 3-way associativity `(A ⋅ R) ⋅ B` vs `A ⋅ (R ⋅ B)` when `A` keeps `:Test` hidden
        # so `:Test` remains a `:hidden` input of the 3-way composite.
        pass_hidden = relay((inputs=[:Result], outputs=[:Result]))
        L3 = compose(compose(pass_hidden, reveal), two_stage_drill())
        R3 = compose(pass_hidden, compose(reveal, two_stage_drill()))
        @test isvalid(L3) && isvalid(R3)
        @test is_isomorphic(apex(L3), apex(R3))
        @test inputs(L3) == inputs(R3) && outputs(L3) == outputs(R3)
        @test input_observability(L3) == input_observability(R3) ==
              [:hidden, :hidden, :observed]
        @test output_observability(L3) == output_observability(R3) == Symbol[]
        revealed_names(o) = Set((decision_name(apex(o), d), variable_name(apex(o), v))
                                for (d, v) in o.revealed_reads)
        @test revealed_names(L3) == revealed_names(R3) == Set([(:Drill, :Test)])
        # `otimes` transports `revealed_reads` cleanly (monoidal interchange law).
        RB2 = otimes(RB, RB)
        @test isvalid(RB2) && length(RB2.revealed_reads) == 2
        # `oapply` with an open revealing composite also preserves revealed reads.
        open_rev_uwd = @relation (oil, t, result) begin
            relay(oil, t, result, oil, t2, result)
            drill(oil, t2, result)
        end
        O_open_rev = oapply(open_rev_uwd, [reveal, two_stage_drill()])
        @test isvalid(O_open_rev)
        @test input_observability(O_open_rev) == [:hidden, :hidden, :observed]
        @test revealed_names(O_open_rev) == Set([(:Drill, :Test)])
        # glue, otimes, id and the semantics read the flags of each foot as they are.
        G = glue(glue(Ph, reveal; along=[:Oil => :Oil, :Test => :Test, :Result => :Result]),
                 two_stage_drill();
                 along=[:Oil => :Oil, :Test => :Test, :Result => :Result])
        @test is_isomorphic(apex(G), apex(C))
        T = otimes(forget, reveal)
        @test input_observability(T) == vcat(input_observability(forget),
                                             input_observability(reveal))
        @test output_observability(T) == vcat(output_observability(forget),
                                              output_observability(reveal))
        for I in (compose(forget, id(codom(forget))), compose(id(dom(reveal)), reveal))
            @test isvalid(I)
        end
        @test output_observability(compose(forget, id(codom(forget)))) ==
              output_observability(forget)
        @test input_observability(compose(id(dom(reveal)), reveal)) ==
              input_observability(reveal)
        # The semantics does not read the flags: the revealing composite is functorial and
        # both bracketings agree with the closed-composite oracle.
        mo = two_stage_model()
        kso = Dict{Symbol,FiniteKernel}(x => kernel(mo, x)
                                        for x in chance_names(syntax(mo)))
        uso = bound_utilities(mo)
        PR = compose(Ph, reveal)
        for σ in collect(all_deterministic_strategies(apex(C)))[1:16:end]
            rC = interpret(C_left, kso, uso, σ)
            rC_right = interpret(C_right, kso, uso, σ)
            @test rC ≈ rC_right
            @test reward(rC)[] ≈ expected_utility(mo, σ)
            @test rC ≈ compose(interpret(PR, kso, uso, σ),
                               interpret(two_stage_drill(), kso, uso, σ))
            @test rC ≈ compose(interpret(Ph, kso, uso, σ),
                               interpret(RB, kso, uso, σ))
            @test interpret(L3, kso, uso, σ) ≈ interpret(R3, kso, uso, σ)
        end

        # oapply. The relay's two ports for the test on one junction must agree, so a relay
        # that flags the test differently on its two feet cannot sit there.
        same = @relation () begin
            test(oil, t, result)
            relay(oil, t, result, oil, t, result)
            drill(oil, t, result)
        end
        e = try
            oapply(same, [Ph, reveal, two_stage_drill()])
        catch err
            err
        end
        @test e isa ObservabilityMismatchError && e.variable == :Test &&
              e.left == :hidden && e.right == :observed
        @test_throws ObservabilityMismatchError oapply(same, [P, forget, blind])
        # On two junctions each keeps its flag, and the colimit joins them into one
        # variable: revealing gives the two-stage diagram, forgetting fails rule 6.
        split = @relation () begin
            test(oil, t, result)
            relay(oil, t, result, oil, t2, result)
            drill(oil, t2, result)
        end
        O = oapply(split, [Ph, reveal, two_stage_drill()])
        @test isvalid(O) && is_isomorphic(apex(O), two_stage_diagram())
        @test_throws NoForgettingError oapply(split, [P, forget, blind])
        @test_throws ObservabilityMismatchError oapply(split,
                                                       [P, forget, two_stage_drill()])
        # An outer port carries the flag of its own junction.
        before = @relation (t,) begin
            test(oil, t, result)
            relay(oil, t, result, oil, t2, result)
        end
        after = @relation (t2,) begin
            test(oil, t, result)
            relay(oil, t, result, oil, t2, result)
        end
        @test output_observability(oapply(before, [Ph, reveal])) == [:hidden]
        @test output_observability(oapply(after, [Ph, reveal])) == [:observed]
        @test outputs(oapply(after, [Ph, reveal])) == [:Test]
    end

    @testset "the grazing diagram split and composed back" begin
        M, H = grazing_management(), grazing_habitat()
        C = compose(M, H)
        @test isvalid(C) && is_isomorphic(apex(C), reference_grazing_diagram())
        E, D = grazing_environment(), grazing_decision()
        C2 = compose(E, D)
        @test isvalid(C2) && is_isomorphic(apex(C2), reference_grazing_diagram())
        @test is_isomorphic(apex(glue(E, D;
                                      along=[:ClimateForecast => :ClimateForecast,
                                             :SoilMoisture => :SoilMoisture,
                                             :CurrentVegetation => :CurrentVegetation])),
                            reference_grazing_diagram())
        # The decision may not read the current vegetation if the boundary hides it.
        e = try
            grazing_decision(; observed=[:ClimateForecast])
        catch err
            err
        end
        @test e == DiagramInterfaceError(3, :CurrentVegetation, :GrazingManagement,
                                         :hidden_input)
        # The same split wired by an undirected wiring diagram.
        uwd = @relation () begin
            management(soil, pressure, vegetation)
            habitat(soil, pressure, vegetation)
        end
        @test is_isomorphic(apex(oapply(uwd, [M, H])), reference_grazing_diagram())
    end

    @testset "unset references survive every composition" begin
        # `utility_ref` is a `Ref` attribute: an unset one is structurally valid, and
        # Catlab's colimits cannot read it, so they run with it held by a placeholder.
        refs(acs) = [subpart(acs, p, attr)
                     for (attr, ob, T) in attrs(acset_schema(acs)) if T === :Ref
                     for p in parts(acs, ob)]
        unset(acs) = count(isnothing, refs(acs))
        held(o) = any(r -> r isa CategoricalBayesianNetworks._UnsetRef, refs(apex(o)))
        id = umbrella_decision_diagram()
        u = add_part!(id, :Utility; utility_name=:Extra)
        add_part!(id, :UtilityInput; utility_node=u, utility_variable=1,
                  utility_position=1)
        @test subpart(id, u, :utility_ref) === nothing
        Bu = Open(id; inputs=[:Weather, :Forecast], observed=[:Forecast])
        before = deepcopy(Bu)
        @test isvalid(Bu)
        uwd = @relation () begin
            chance(weather, forecast)
            decide(weather, forecast)
        end
        for (C, n) in ((compose(A, Bu), 1),
                       (glue(A, Bu; along=[:Weather => :Weather, :Forecast => :Forecast]), 1),
                       (otimes(Bu, Bu), 2), (oapply(uwd, [A, Bu]), 1))
            @test isvalid(C) && unset(apex(C)) == n && !held(C)
        end
        @test Bu == before
    end
end
