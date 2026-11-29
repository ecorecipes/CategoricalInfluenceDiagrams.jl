@testset "compose_structural and InfluenceWiringDiagram" begin
    @testset "compose_structural on OpenInfluenceDiagram" begin
        A = umbrella_chance()
        B = umbrella_decision()

        # Matches compose(A, B; no_forgetting=false) mathematically, with :compose_structural event.
        Cs = compose_structural(A, B)
        C = compose(A, B)
        @test Cs isa OpenInfluenceDiagram && isvalid(Cs)
        @test Cs == C
        @test is_isomorphic(apex(Cs), umbrella_diagram())
        @test last(history(Cs)).kind === :compose_structural
        @test last(history(Cs)).inputs == [:Weather, :Forecast]
        @test last(history(Cs)).witness.shared == [:Weather, :Forecast]

        # Skips Rule 6 (no-forgetting) by default for incremental construction.
        P = two_stage_test(; observed=[:Result])
        Q_forget = two_stage_drill(; information=(:Result,), observed=[:Result])
        @test_throws NoForgettingError compose(P, Q_forget)
        PQ = compose_structural(P, Q_forget)
        @test isvalid(PQ)
        @test nparts(apex(PQ), :Decision) == 2
        @test last(history(PQ)).kind === :compose_structural
        @test_throws NoForgettingError compose_structural(P, Q_forget; no_forgetting=true)

        # Retains distinct equally named unglued internal variables (unlike name-safe compose).
        left_id = influence_diagram(:Hidden => [:h1, :h2], :Bridge => [:b1, :b2];
                                    mechanisms=[:Hidden => (), :Bridge => :Hidden],
                                    closed=false)
        right_id = influence_diagram(:Bridge => [:b1, :b2], :Hidden => [:h1, :h2],
                                     :Act => [:a1, :a2];
                                     mechanisms=[:Hidden => :Bridge],
                                     decisions=[:Act => :Bridge],
                                     utilities=[:U => (:Hidden, :Act)], closed=false)
        L = Open(left_id; outputs=[:Bridge], observed=[:Bridge])
        R = Open(right_id; inputs=[:Bridge], observed=[:Bridge])
        @test_throws DuplicateNameError compose(L, R)
        LR = compose_structural(L, R)
        @test isvalid(LR; unique_names=false)
        @test count(==(:Hidden), variable_names(apex(LR))) == 2
        @test nparts(apex(LR), :Variable) == 4
        @test last(history(LR)).kind === :compose_structural

        # Still enforces interface and observability matching.
        @test_throws ObservabilityMismatchError compose_structural(umbrella_chance(;
                                                                                   observed=Symbol[]),
                                                                   B)
        @test_throws InterfaceMismatchError compose_structural(Open(umbrella_chance_diagram();
                                                                    outputs=[:Forecast,
                                                                             :Weather]), B)
    end

    @testset "DecisionBox and UtilityBox values" begin
        db1 = DecisionBox(:Umbrella)
        db2 = DecisionBox(:Umbrella, [:Coat])
        @test db1 == DecisionBox(:Umbrella, Symbol[])
        @test db1 != db2
        @test hash(db2) == hash(DecisionBox(:Umbrella, [:Coat]))
        @test sprint(show, db2) == "Umbrella"

        ub1 = UtilityBox(:U)
        ub2 = UtilityBox(:U, NamedRef("U"))
        @test ub1 == UtilityBox(:U, NoRef())
        @test ub1 != ub2
        @test hash(ub2) == hash(UtilityBox(:U, NamedRef("U")))
        @test sprint(show, ub2) == "U"
    end

    @testset "to_wiring_diagram and lossless from_wiring_diagram round-trips" begin
        # 1. Umbrella diagram (closed)
        umb = umbrella_diagram()
        d_umb = to_wiring_diagram(umb)
        @test d_umb isa InfluenceWiringDiagram
        @test d_umb isa WiringDiagram{ThCopyDiscardCategory.Meta.T}
        @test copy(d_umb) == d_umb && copy(d_umb) isa InfluenceWiringDiagram
        @test isempty(input_ports(d_umb))
        @test Set(p.name for p in output_ports(d_umb)) ==
              Set([:Weather, :Forecast, :Umbrella])
        # 2 mechanisms + 1 decision + 1 utility = 4 boxes
        @test nboxes(d_umb) == 4
        dec_boxes = [box(d_umb, b)
                     for b in box_ids(d_umb) if box(d_umb, b).value isa DecisionBox]
        util_boxes = [box(d_umb, b)
                      for b in box_ids(d_umb) if box(d_umb, b).value isa UtilityBox]
        mech_boxes = [box(d_umb, b)
                      for b in box_ids(d_umb) if box(d_umb, b).value isa MechanismBox]
        @test length(mech_boxes) == 2
        @test length(dec_boxes) == 1
        @test length(util_boxes) == 1
        @test [p.name for p in input_ports(only(dec_boxes))] == [:Forecast]
        @test [p.name for p in output_ports(only(dec_boxes))] == [:Umbrella]
        @test [p.name for p in input_ports(only(util_boxes))] == [:Weather, :Umbrella]
        @test isempty(output_ports(only(util_boxes)))

        umb_rt, ins, outs = from_wiring_diagram(d_umb)
        @test umb_rt isa InfluenceDiagram
        @test is_isomorphic(umb_rt, umb)
        @test canonicalize(umb_rt) == canonicalize(umb)
        @test isempty(ins)
        @test outs == [p.name for p in output_ports(d_umb)]

        # Model method delegates to syntax.
        umb_m = umbrella_model()
        d_umb_m = to_wiring_diagram(umb_m)
        umb_m_rt, _, _ = from_wiring_diagram(d_umb_m)
        @test is_isomorphic(umb_m_rt, syntax(umb_m))
        @test canonicalize(umb_m_rt) == canonicalize(syntax(umb_m))

        # 2. Two-stage oil wildcatter (2 decisions, 2 utilities, information arcs)
        ts = two_stage_diagram()
        d_ts = to_wiring_diagram(ts)
        ts_rt, ts_ins, ts_outs = from_wiring_diagram(d_ts)
        @test is_isomorphic(ts_rt, ts)
        @test canonicalize(ts_rt) == canonicalize(ts)
        @test isempty(ts_ins)
        @test Set(ts_outs) == Set(variable_names(ts))

        # 3. Reference grazing diagram (SPEC §46)
        gr = reference_grazing_diagram()
        d_gr = to_wiring_diagram(gr)
        gr_rt, _, _ = from_wiring_diagram(d_gr)
        @test is_isomorphic(gr_rt, gr)
        @test canonicalize(gr_rt) == canonicalize(gr)

        # 4. Explicit DecisionPrecedence and decision_name != variable_name round-trip!
        custom = influence_diagram(:S => [:lo, :hi], :Act1 => [:a, :b], :Act2 => [:c, :d];
                                   mechanisms=[:S => ()],
                                   utilities=[:U => (:S, :Act1, :Act2)],
                                   closed=false,
                                   space_refs=Dict(:S => NamedRef("sp_S")),
                                   kernel_refs=Dict(:S => NamedRef("k_S")),
                                   utility_refs=Dict(:U => NamedRef("u_U")))
        add_decision!(custom, :Act1; information=[:S], name=:Dec1)
        add_decision!(custom, :Act2; information=[:S, :Act1], name=:Dec2)
        add_precedence!(custom, :Dec1 => :Dec2)
        d_cust = to_wiring_diagram(custom)
        dec1_box = only([box(d_cust, b)
                         for b in box_ids(d_cust)
                         if box(d_cust, b).value isa DecisionBox &&
                            box(d_cust, b).value.name === :Dec1])
        @test dec1_box.value.precedes == [:Dec2]
        cust_rt, _, _ = from_wiring_diagram(d_cust)
        @test is_isomorphic(cust_rt, custom)
        @test canonicalize(cust_rt) == canonicalize(custom)
        @test length(precedences(cust_rt)) == 1
        @test decision_names(cust_rt) == [:Dec1, :Dec2]
        @test utility_ref(cust_rt, :U) == NamedRef("u_U")

        # 5. OpenInfluenceDiagram: open interface ports preserved!
        B = umbrella_decision()
        dB = to_wiring_diagram(B)
        @test [p.name for p in input_ports(dB)] == [:Weather, :Forecast]
        @test isempty(output_ports(dB))
        B_rt, insB, outsB = from_wiring_diagram(dB)
        @test is_isomorphic(B_rt, apex(B))
        @test canonicalize(B_rt) == canonicalize(apex(B))
        @test insB == [:Weather, :Forecast]
        @test outsB == Symbol[]

        P = two_stage_test()
        dP = to_wiring_diagram(P)
        @test isempty(input_ports(dP))
        @test [p.name for p in output_ports(dP)] == [:Oil, :Test, :Result]
        P_rt, insP, outsP = from_wiring_diagram(dP)
        @test is_isomorphic(P_rt, apex(P))
        @test insP == Symbol[]
        @test outsP == [:Oil, :Test, :Result]

        # Pass-through and copied outputs on an open influence diagram.
        Q_out = Open(apex(two_stage_drill()); inputs=[:Oil, :Test, :Result],
                     outputs=[:Drill, :Result, :Drill], observed=[:Test, :Result])
        dQ = to_wiring_diagram(Q_out)
        Q_rt, insQ, outsQ = from_wiring_diagram(dQ)
        @test is_isomorphic(Q_rt, apex(Q_out))
        @test insQ == [:Oil, :Test, :Result]
        @test outsQ == [:Drill, :Result, :Drill]

        # Graphviz rendering works via Catlab's renderer.
        g = to_graphviz(d_umb)
        @test g !== nothing
    end

    @testset "wiring diagram error cases" begin
        X = VariablePort(:X, [:a, :b])
        Y = VariablePort(:Y, [:u, :v])

        # UtilityBox with an output port is rejected.
        d = InfluenceWiringDiagram([X], [X])
        b = add_box!(d, Box(UtilityBox(:U), [X], [Y]))
        add_wire!(d, Port(input_id(d), OutputPort, 1) => Port(b, InputPort, 1))
        add_wire!(d, Port(input_id(d), OutputPort, 1) => Port(output_id(d), InputPort, 1))
        e = try
            from_wiring_diagram(d)
        catch err
            err
        end
        @test e isa WiringDiagramError && e.what == :outputs

        # DecisionBox with 2 output ports is rejected.
        d2 = InfluenceWiringDiagram([X], [X])
        b2 = add_box!(d2, Box(DecisionBox(:D), [X], [X, Y]))
        add_wire!(d2, Port(input_id(d2), OutputPort, 1) => Port(b2, InputPort, 1))
        add_wire!(d2,
                  Port(input_id(d2), OutputPort, 1) => Port(output_id(d2), InputPort, 1))
        @test_throws WiringDiagramError from_wiring_diagram(d2)

        # Unset utility_ref raises MissingAttributeError before building boxes.
        unset = deepcopy(umbrella_diagram())
        u = utility_id(unset, :U)
        set_subpart!(unset, u, :utility_ref, nothing)
        @test_throws MissingAttributeError to_wiring_diagram(unset)

        # Input variable carrying a decision raises DiagramInterfaceError.
        @test_throws DiagramInterfaceError to_wiring_diagram(umbrella_diagram();
                                                             inputs=[:Umbrella])
    end
end
