using Catlab.CategoricalAlgebra: ACSetTransformation, force, is_natural, infer_acset_cat

function _strat_umbrella_chance()
    id = influence_diagram(:Weather => [:sunny, :rainy],
                           :Forecast => [:sunny, :cloudy, :rainy];
                           mechanisms=[:Weather => (), :Forecast => :Weather], closed=false)
    return Open(id; outputs=[:Weather, :Forecast], observed=[:Forecast])
end

function _strat_umbrella_decision()
    id = influence_diagram(:Weather => [:sunny, :rainy],
                           :Forecast => [:sunny, :cloudy, :rainy],
                           :Umbrella => [:take, :leave]; decisions=[:Umbrella => :Forecast],
                           utilities=[:U => (:Weather, :Umbrella)], closed=false)
    return Open(id; inputs=[:Weather, :Forecast], observed=[:Forecast])
end

function _strat_two_stage_test()
    id = influence_diagram(:Oil => [:dry, :wet], :Test => [:test, :skip],
                           :Result => [:pos, :neg, :none];
                           mechanisms=[:Oil => (), :Result => (:Oil, :Test)],
                           decisions=[:Test => Symbol[]], utilities=[:TestCost => :Test],
                           closed=false)
    return Open(id; outputs=[:Oil, :Test, :Result], observed=[:Test, :Result])
end

function _strat_two_stage_drill()
    id = influence_diagram(:Oil => [:dry, :wet], :Test => [:test, :skip],
                           :Result => [:pos, :neg, :none], :Drill => [:drill, :dont];
                           decisions=[:Drill => (:Test, :Result)],
                           utilities=[:Payoff => (:Oil, :Drill)], closed=false)
    return Open(id; inputs=[:Oil, :Test, :Result], observed=[:Test, :Result])
end

@testset "Influence-diagram stratification via 9-sort Catlab pullbacks" begin
    @testset "9-sort pullback commutativity, naturality, and validation" begin
        id = two_stage_diagram()
        u = unlabel_influence_diagram(id)
        @test u isa InfluenceDiagramStruct
        @test nparts(u, :Variable) == nparts(id, :Variable)
        @test nparts(u, :Decision) == nparts(id, :Decision)
        @test nparts(u, :Utility) == nparts(id, :Utility)
        @test nparts(u, :InformationInput) == nparts(id, :InformationInput)
        @test nparts(u, :UtilityInput) == nparts(id, :UtilityInput)

        type_net = id_type_net(; variable_types=[:local])
        @test nparts(type_net, :Variable) == 1
        @test nparts(type_net, :State) == 1
        @test nparts(type_net, :Mechanism) == 1
        @test nparts(type_net, :Input) == 1
        @test nparts(type_net, :Decision) == 1
        @test nparts(type_net, :InformationInput) == 1
        @test nparts(type_net, :Utility) == 1
        @test nparts(type_net, :UtilityInput) == 1
        @test nparts(type_net, :DecisionPrecedence) == 1

        # Add explicit precedence on a base diagram to exercise all 9 sorts non-trivially.
        id_prec = deepcopy(id)
        add_precedence!(id_prec, :Test => :Drill)

        tm = typed_influence_diagram(id_prec, type_net)
        ts_seq = stratum_influence_diagram([:north, :south], type_net;
                                           decision_order=:sequential)
        ts_none = stratum_influence_diagram([:north, :south], type_net;
                                            decision_order=:none)
        @test tm isa TypedInfluenceDiagram
        @test ts_seq isa TypedInfluenceDiagram
        @test is_natural(tm.type_map)
        @test is_natural(ts_seq.type_map)
        @test is_natural(ts_none.type_map)
        @test nparts(ts_seq.diagram, :DecisionPrecedence) ==
              nparts(ts_none.diagram, :DecisionPrecedence) + 1
        @test occursin("TypedInfluenceDiagram", sprint(show, tm))

        strat = stratify(tm, ts_seq)
        @test strat isa StratifiedInfluenceDiagram
        @test occursin("StratifiedInfluenceDiagram", sprint(show, strat))
        @test validate(strat.diagram; closed=true, unique_names=true) === nothing
        @test is_natural(strat.proj1)
        @test is_natural(strat.proj2)

        cat = infer_acset_cat(codom(tm.type_map))
        @test force(compose[cat](strat.proj1, tm.type_map)) ==
              force(compose[cat](strat.proj2, ts_seq.type_map))
        @test unlabel_influence_diagram(strat.diagram) == apex(strat.pullback_cone)

        @test nparts(strat.diagram, :Variable) == 2 * nparts(id_prec, :Variable)
        @test nparts(strat.diagram, :Decision) == 2 * nparts(id_prec, :Decision)
        @test nparts(strat.diagram, :Utility) == 2 * nparts(id_prec, :Utility)
        @test nparts(strat.diagram, :DecisionPrecedence) == 3
        @test strat.decision_map[(:Test, :north)] == :Test_north
        @test strat.decision_map[(:Drill, :south)] == :Drill_south
        @test strat.utility_map[(:Payoff, :north)] == :Payoff_north

        # Overloads accepting explicit ACSetTransformation, NamedTuple, and Dict specs.
        @test is_isomorphic(stratify(id_prec, ts_seq, tm.type_map).diagram, strat.diagram)
        @test is_isomorphic(stratify(id_prec, ts_seq,
                                     (variable_types=Dict(:Oil => :local),)).diagram,
                            strat.diagram)
        @test is_isomorphic(stratify(id_prec, ts_seq, Dict(:Oil => :local)).diagram,
                            strat.diagram)

        # Cross-stratum information coupling via pullback on InformationInput.
        strat_info = stratify(umbrella_diagram(), [:p1, :p2];
                              info_coupled_edges=[:Forecast => :Umbrella],
                              info_coupling=[:p1 => :p2])
        @test validate(strat_info.diagram; closed=true, unique_names=true) === nothing
        @test information_names(strat_info.diagram, :Umbrella_p1) == [:Forecast_p1]
        @test information_names(strat_info.diagram, :Umbrella_p2) ==
              [:Forecast_p2, :Forecast_p1]

        # Non-natural map rejected by TypedInfluenceDiagram inner constructor.
        bad_tn = id_type_net(; variable_types=[:a, :b])
        bad_id = umbrella_diagram()
        bad_map = ACSetTransformation((Variable=[1, 2, 1], State=[1, 1, 1, 1, 1, 1, 1],
                                       Mechanism=[1, 2], Input=[1], Decision=[1],
                                       InformationInput=[1], Utility=[1],
                                       UtilityInput=[1, 1], DecisionPrecedence=Int[]),
                                      unlabel_influence_diagram(bad_id),
                                      unlabel_influence_diagram(bad_tn))
        @test !is_natural(bad_map)
        @test_throws ArgumentError TypedInfluenceDiagram(bad_id, bad_tn, bad_map)
    end

    @testset "Observability preservation, IDEvent(:stratify), ==, and derivation_card" begin
        B = _strat_umbrella_decision()
        res = stratify(B, [:p1, :p2])
        open_s = res.diagram
        @test open_s isa OpenInfluenceDiagram
        @test validate(open_s) === nothing
        @test inputs(open_s) == [:Weather_p1, :Forecast_p1, :Weather_p2, :Forecast_p2]
        @test input_observability(open_s) == [:hidden, :observed, :hidden, :observed]
        @test observed_inputs(open_s) == [:Forecast_p1, :Forecast_p2]
        @test outputs(open_s) == Symbol[]
        @test output_observability(open_s) == Symbol[]

        # Immutable provenance history includes :open and :stratify.
        hist = history(open_s)
        @test [e.kind for e in hist] == [:open, :stratify]
        ev = last(hist)
        @test ev.kind === :stratify
        @test ev.target === :pullback
        @test ev.witness.commutes === true
        @test ev.witness.base_summary ==
              (variables=3, mechanisms=0, decisions=1, utilities=1)
        @test ev.witness.strata_summary.variables == 2
        @test ev.witness.pullback_summary ==
              (variables=6, mechanisms=0, decisions=2, utilities=2)
        # Mutating returned history copy does not mutate open_s.
        push!(hist, IDEvent(:open, :fake))
        @test length(history(open_s)) == 2

        # Mathematical equality and hash ignore provenance history.
        fresh = Open(apex(open_s); inputs=inputs(open_s), outputs=outputs(open_s),
                     observed=observed_inputs(open_s))
        @test history(fresh) != history(open_s)
        @test open_s == fresh
        @test hash(open_s) == hash(fresh)

        # derivation_card renders the :stratify event and witness cleanly.
        card = derivation_card(open_s; title="Stratified umbrella decision")
        @test occursin("# Derivation card: Stratified umbrella decision", card)
        @test occursin("`stratify`", card)
        @test occursin("commutes=true", card)
        @test occursin("`Forecast_p1`", card)
        @test occursin("`observed`", card)
    end

    @testset "Open composition distributivity (⋅ and ⊗)" begin
        # 1. Umbrella split: A ⋅ B
        A = _strat_umbrella_chance()
        B = _strat_umbrella_decision()
        lhs_u = stratify(A ⋅ B, [:north, :south])
        sA = stratify(A, [:north, :south])
        sB = stratify(B, [:north, :south])
        rhs_u = sA.diagram ⋅ sB.diagram

        @test validate(lhs_u.diagram) === nothing
        @test validate(rhs_u) === nothing
        @test inputs(lhs_u.diagram) == inputs(rhs_u) == Symbol[]
        @test outputs(lhs_u.diagram) == outputs(rhs_u) == Symbol[]
        @test is_isomorphic(apex(lhs_u.diagram), apex(rhs_u))

        # 2. Two-stage split with decisions on BOTH sides: Rule 6 holds cleanly!
        T1 = _strat_two_stage_test()
        T2 = _strat_two_stage_drill()
        lhs_ts = stratify(T1 ⋅ T2, [:p1, :p2])
        sT1 = stratify(T1, [:p1, :p2])
        sT2 = stratify(T2, [:p1, :p2])
        rhs_ts = sT1.diagram ⋅ sT2.diagram

        @test validate(lhs_ts.diagram) === nothing
        @test validate(rhs_ts) === nothing
        @test output_observability(sT1.diagram) ==
              [:hidden, :observed, :observed, :hidden, :observed, :observed]
        @test input_observability(sT2.diagram) == output_observability(sT1.diagram)
        @test is_isomorphic(apex(lhs_ts.diagram), apex(rhs_ts))

        # 3. Tensor distributivity: stratify(A ⊗ B2, S) ≅ stratify(A, S) ⊗ stratify(B2, S)
        # Use disjointly named open diagram C alongside A.
        C_id = influence_diagram(:Sensor => [:low, :high], :Act => [:off, :on];
                                 mechanisms=[:Sensor => ()], decisions=[:Act => :Sensor],
                                 utilities=[:Cost => :Act], closed=false)
        C = Open(C_id; outputs=[:Sensor, :Act], observed=[:Sensor])
        lhs_ten = stratify(A ⊗ C, [:p1, :p2])
        sA_p = stratify(A, [:p1, :p2])
        sC = stratify(C, [:p1, :p2])
        rhs_ten = sA_p.diagram ⊗ sC.diagram

        @test validate(lhs_ten.diagram) === nothing
        @test validate(rhs_ten) === nothing
        @test is_isomorphic(apex(lhs_ten.diagram), apex(rhs_ten))
        @test sort(outputs(lhs_ten.diagram)) == sort(outputs(rhs_ten))
        @test sort(observed_outputs(lhs_ten.diagram)) == sort(observed_outputs(rhs_ten))
    end

    @testset "Shared regional decision vs per-stratum local decisions" begin
        # Regional manager chooses one regional action affecting all local patches,
        # incurring one regional cost plus additive per-patch conservation benefits.
        base_id = influence_diagram(:RegionalAction => [:low, :high],
                                    :PatchHealth => [:poor, :good];
                                    mechanisms=[:PatchHealth => :RegionalAction],
                                    decisions=[:RegionalAction => Symbol[]],
                                    utilities=[:RegionalCost => :RegionalAction,
                                               :PatchBenefit => (:RegionalAction,
                                                                 :PatchHealth)])

        strat_reg = stratify(base_id, [:p1, :p2, :p3]; shared_variables=[:RegionalAction],
                             shared_utilities=[:RegionalCost])
        @test validate(strat_reg.diagram; closed=true, unique_names=true) === nothing
        # Exactly 1 shared regional decision and 1 shared regional cost!
        @test decision_names(strat_reg.diagram) == [:RegionalAction]
        @test sort(utility_names(strat_reg.diagram)) ==
              [:PatchBenefit_p1, :PatchBenefit_p2, :PatchBenefit_p3, :RegionalCost]
        @test sort(variable_names(strat_reg.diagram)) ==
              [:PatchHealth_p1, :PatchHealth_p2, :PatchHealth_p3, :RegionalAction]
        @test variable_name.(Ref(strat_reg.diagram),
                             parents(strat_reg.diagram, :PatchHealth_p2)) ==
              [:RegionalAction]

        # Optimize with exact model semantics: 1 regional decision means both DVE and
        # ExhaustivePolicySearch work directly without any no-forgetting repair.
        base_m = InfluenceDiagramModel(base_id)
        base_m = bind_cpt(base_m, :PatchHealth => [3//4 1//4; 1//4 3//4])
        base_m = bind_utility(base_m,
                              :RegionalCost => TabularUtility([FiniteAxis(:RegionalAction,
                                                                          [:low, :high])],
                                                              Rational{Int}[0 // 1,
                                                                            -40 // 1]))
        base_m = bind_utility(base_m,
                              :PatchBenefit => TabularUtility([FiniteAxis(:RegionalAction,
                                                                          [:low, :high]),
                                                               FiniteAxis(:PatchHealth,
                                                                          [:poor, :good])],
                                                              Rational{Int}[0//1 60//1;
                                                                            0//1 60//1]))
        # Single patch: low -> 0 + 0.25*60 = 15; high -> -40 + 0.75*60 = 5 => low wins (15)!
        sol_1 = optimize(base_m; backend=DecisionVariableElimination(; stable=true))
        @test sol_1.expected_utility == 15.0

        # 3 patches sharing 1 regional cost:
        # low -> 0 + 3*15 = 45; high -> -40 + 3*45 = 95 => high wins (95)!!
        reg_m = stratify(base_m, [:p1, :p2, :p3]; shared_variables=[:RegionalAction],
                         shared_utilities=[:RegionalCost])
        sol_reg_dve = optimize(reg_m; backend=DecisionVariableElimination(; stable=true))
        sol_reg_ex = optimize(reg_m; backend=ExhaustivePolicySearch())
        @test sol_reg_dve.expected_utility == 95.0
        @test sol_reg_ex.expected_utility == 95.0

        # Contrast: per-stratum local decisions replicate the decision & cost per patch!
        loc_m = stratify(base_m, [:p1, :p2, :p3])
        @test length(decisions(syntax(loc_m))) == 3
        @test length(utilities(syntax(loc_m))) == 6
        sol_loc = optimize(loc_m; backend=ExhaustivePolicySearch())
        @test sol_loc.expected_utility == 3 * 15.0
    end

    @testset "Exact additive utility decomposition (including exact Rational arithmetic)" begin
        # Exact Rational umbrella model (binary Forecast for tiny exhaustive search on 3 patches).
        id = influence_diagram(:Weather => [:sunny, :rainy], :Forecast => [:good, :bad],
                               :Umbrella => [:take, :leave];
                               mechanisms=[:Forecast => :Weather],
                               decisions=[:Umbrella => :Forecast],
                               utilities=[:U => (:Weather, :Umbrella)])
        m = InfluenceDiagramModel(id)
        m = bind_kernel(m, :Weather => state(space(m, :Weather), [3 // 5, 2 // 5]))
        m = bind_cpt(m, :Forecast => [4//5 1//5; 1//4 3//4])
        u_tab = Rational{Int}[20//1 100//1; 70//1 0//1]
        m = bind_utility(m,
                         :U => TabularUtility([FiniteAxis(:Weather, [:sunny, :rainy]),
                                               FiniteAxis(:Umbrella, [:take, :leave])],
                                              u_tab))

        # Exact expected utility of 1 patch:
        # P(sunny, good) = 12/25, P(rainy, good) = 1/10 = 5/50 -> wait:
        # Forecast=good: leave gives 12/25*100 + 1/10*0 = 48; take gives 12/25*20 + 1/10*70 = 48/5 + 7 = 83/5 = 16.6 -> leave (48)
        # Forecast=bad: leave gives 3/25*100 + 3/10*0 = 12; take gives 3/25*20 + 3/10*70 = 12/5 + 21 = 117/5 = 23.4 -> take (23.4)
        # Total exact V* = 48 + 117/5 = 357/5 = 71.4
        v_exact = 357 // 5
        sol_base = optimize(m; backend=DecisionVariableElimination(; stable=true))
        @test sol_base.expected_utility == Float64(v_exact)

        # 1. Independent 2-patch stratification (unweighted: w = [1, 1])
        m2, w2 = stratify_with_witness(m, [:p1, :p2])
        @test utility(m2, :U_p1) isa TabularUtility{Rational{Int}}
        @test utility(m2, :U_p2) isa TabularUtility{Rational{Int}}
        @test last(history(m2)).kind === :stratify
        sol2_ex = optimize(m2; backend=ExhaustivePolicySearch())
        @test sol2_ex.expected_utility ≈ Float64(2 * v_exact)

        # With no_forgetting = true, DecisionVariableElimination also solves it directly!
        m2_nf = stratify(m, [:p1, :p2]; no_forgetting=true)
        sol2_dve = optimize(m2_nf; backend=DecisionVariableElimination(; stable=true))
        @test sol2_dve.expected_utility == Float64(2 * v_exact)

        # Verify interpret on closed Open(syntax(m2)) matches V* exactly!
        open_m2 = Open(syntax(m2))
        rk2 = interpret(open_m2, m2, sol2_ex.strategy)
        @test only(reward(rk2)) ≈ Float64(2 * v_exact)

        # 2. Weighted 3-patch stratification with exact Rational weights!
        ws = Dict(:p1 => 1 // 2, :p2 => 1 // 3, :p3 => 1 // 6)
        m3, w3 = stratify_with_witness(m, [:p1, :p2, :p3]; weights=ws)
        @test utility(m3, :U_p1) isa TabularUtility{Rational{Int}}
        @test utility(m3, :U_p2) isa TabularUtility{Rational{Int}}
        @test utility(m3, :U_p3) isa TabularUtility{Rational{Int}}
        @test utility(m3, :U_p1).table == (1 // 2) .* u_tab
        @test utility(m3, :U_p2).table == (1 // 3) .* u_tab
        @test utility(m3, :U_p3).table == (1 // 6) .* u_tab

        expected_3 = (1 // 2 + 1 // 3 + 1 // 6) * v_exact
        sol3_ex = optimize(m3; backend=ExhaustivePolicySearch())
        @test sol3_ex.expected_utility ≈ Float64(expected_3)
        m3_nf = stratify(m, [:p1, :p2, :p3]; weights=ws, no_forgetting=true)
        sol3_dve = optimize(m3_nf; backend=DecisionVariableElimination(; stable=true))
        @test sol3_dve.expected_utility == Float64(expected_3)

        # Non-unit sum exact Rational weights: w = [2//1, 3//2, 5//2] (sum = 6)
        ws2 = Dict(:p1 => 2 // 1, :p2 => 3 // 2, :p3 => 5 // 2)
        m3_scaled = stratify(m, [:p1, :p2, :p3]; weights=ws2, no_forgetting=true)
        sol3_scaled = optimize(m3_scaled;
                               backend=DecisionVariableElimination(; stable=true))
        @test sol3_scaled.expected_utility == Float64(6 * v_exact)

        # Interpret matches optimize on weighted 3-patch stratified diagram.
        rk3 = interpret(Open(syntax(m3)), m3, sol3_ex.strategy)
        @test only(reward(rk3)) ≈ Float64(expected_3)

        # 3. FunctionUtility additive lifting
        fn_u = Dict{Symbol,AbstractUtility}(:U => FunctionUtility([:Weather, :Umbrella],
                                                                  (w, a) -> (w === :sunny &&
                                                                             a === :leave ?
                                                                             100.0 :
                                                                             w === :rainy &&
                                                                             a === :take ?
                                                                             70.0 :
                                                                             w === :sunny ?
                                                                             20.0 : 0.0)))
        lifted_fn = lift_utilities(w2, fn_u; weights=Dict(:p1 => 2.0, :p2 => 0.5))
        @test lifted_fn[:U_p1] isa FunctionUtility
        @test utility_value(lifted_fn[:U_p1], :sunny, :leave) == 200.0
        @test utility_value(lifted_fn[:U_p2], :rainy, :take) == 35.0
    end

    @testset "Cross-patch spatial spillover coupling changes downstream optimal action & value" begin
        # Disease/pest management diagram:
        # Treat (action) -> Risk (low/high) -> Outbreak (none/severe)
        # Utility U(Treat, Outbreak): treating costs 12, severe outbreak costs 100.
        base_id = influence_diagram(:Treat => [:skip, :treat], :Risk => [:low, :high],
                                    :Outbreak => [:none, :severe];
                                    mechanisms=[:Risk => :Treat, :Outbreak => :Risk],
                                    decisions=[:Treat => Symbol[]],
                                    utilities=[:U => (:Treat, :Outbreak)])
        base_m = InfluenceDiagramModel(base_id)
        # Skipping treatment -> high risk (0.9); treating -> low risk (0.9).
        base_m = bind_cpt(base_m, :Risk => [0.1 0.9; 0.9 0.1])
        # Low risk -> 0.1 severe; high risk -> 0.8 severe.
        base_m = bind_cpt(base_m, :Outbreak => [0.9 0.1; 0.2 0.8])
        # On an isolated patch:
        # skip:  P(severe) = 0.1*0.1 + 0.9*0.8 = 0.73 -> EU = -73.0
        # treat: P(severe) = 0.9*0.1 + 0.1*0.8 = 0.17 -> EU = -12 - 17 = -29.0
        # Wait: let's also make treatment costly enough (cost = 40) that:
        # With cost = 40 on base patch:
        # skip:  -73.0 vs treat: -40 - 17 = -57.0 (treat wins)
        # Now try cost = 60 on base patch:
        # skip:  -73.0 vs treat: -60 - 17 = -77.0 (skip wins on isolated patch!)
        # With strong spillover Risk_p1 -> Outbreak_p2 (pooled with any-high or mixing):
        # If p1 skips, Risk_p1 is high (0.9) and spills over to p2, making Outbreak_p2
        # severe even if p2 treats! So treating p1 saves BOTH p1 and p2!!
        base_m = bind_utility(base_m, :U => [0.0 -100.0; -60.0 -160.0])

        sol_single = optimize(base_m; backend=ExhaustivePolicySearch())
        @test sol_single.expected_utility ≈ -73.0
        @test sol_single.strategy[:Treat] == DeterministicPolicy(:Treat, FiniteAxis[],
                                                                 FiniteAxis(:Treat,
                                                                            [:skip,
                                                                             :treat]),
                                                                 :skip)

        # 1. Spillover via :pooled with deterministic any-high pool_fn:
        # Outbreak_p2 sees high risk if EITHER Risk_p2 OR Risk_p1 is high!
        any_high = sts -> (:high in sts ? :high : :low)
        m_spill_pool = stratify(base_m, [:p1, :p2]; coupled_edges=[:Risk => :Outbreak],
                                coupling=[:p1 => :p2], template=:pooled, pool_fn=any_high)
        @test variable_name.(Ref(syntax(m_spill_pool)),
                             parents(syntax(m_spill_pool), :Outbreak_p2)) ==
              [:Risk_p2, :Risk_p1]

        # Compare optimal downstream action on p2 when upstream p1 is fixed to :skip vs :treat!
        m_p1_skip = do_intervention(m_spill_pool, :Treat_p1 => :skip)
        m_p1_treat = do_intervention(m_spill_pool, :Treat_p1 => :treat)
        sol_given_skip = optimize(m_p1_skip; backend=ExhaustivePolicySearch())
        sol_given_treat = optimize(m_p1_treat; backend=ExhaustivePolicySearch())

        # When p1 skips, Risk_p1 is almost always high (0.9), so treating p2 barely helps -> p2 skips!
        @test sol_given_skip.strategy[:Treat_p2] ==
              DeterministicPolicy(:Treat_p2, FiniteAxis[],
                                  FiniteAxis(:Treat_p2, [:skip, :treat]), :skip)
        # When p1 treats, Risk_p1 is low (0.9), so treating p2 strongly reduces Outbreak_p2,
        # and downstream value increases dramatically compared to when p1 skipped!
        @test sol_given_treat.expected_utility > sol_given_skip.expected_utility

        # Now make p2's treatment cheaper (cost = 45) so upstream action flips p2's optimal action!
        u_p2_cheaper = TabularUtility([FiniteAxis(:Treat, [:skip, :treat]),
                                       FiniteAxis(:Outbreak, [:none, :severe])],
                                      [0.0 -100.0; -45.0 -145.0])
        m_spill_flip = stratify(base_m, [:p1, :p2]; coupled_edges=[:Risk => :Outbreak],
                                coupling=[:p1 => :p2], template=:pooled, pool_fn=any_high,
                                utility_per_stratum=Dict(:p2 => Dict(:U => u_p2_cheaper)))
        sol_flip_skip = optimize(do_intervention(m_spill_flip, :Treat_p1 => :skip);
                                 backend=ExhaustivePolicySearch())
        sol_flip_treat = optimize(do_intervention(m_spill_flip, :Treat_p1 => :treat);
                                  backend=ExhaustivePolicySearch())
        # When p1 skips, treating p2 only lowers P(severe_p2) by 0.1*(0.8-0.1)*0.8 = 0.056 -> saves 5.6 < 45 => p2 skips!
        @test sol_flip_skip.strategy[:Treat_p2].table[] === :skip
        # When p1 treats, treating p2 lowers P(severe_p2) by 0.9*(0.8-0.1)*0.8 = 0.504 -> saves 50.4 > 45 => p2 treats!
        @test sol_flip_treat.strategy[:Treat_p2].table[] === :treat
        @test sol_flip_treat.expected_utility > sol_flip_skip.expected_utility

        # 2. Spillover via :conditional_coupling with coupling_strength = 0.6!
        m_spill_cc = stratify(base_m, [:p1, :p2]; coupled_edges=[:Risk => :Outbreak],
                              coupling=[:p1 => :p2], template=:conditional_coupling,
                              coupling_strength=0.6,
                              utility_per_stratum=Dict(:p2 => Dict(:U => u_p2_cheaper)))
        sol_cc = optimize(m_spill_cc; backend=ExhaustivePolicySearch())
        sol_cc_nf = optimize(with_no_forgetting(m_spill_cc);
                             backend=DecisionVariableElimination())
        @test sol_cc_nf.expected_utility >= sol_cc.expected_utility - 1e-10
        # Because upstream p1 spills over 60% into p2, treating p1 benefits BOTH patches,
        # so the joint optimum chooses :treat on p1 (unlike the isolated optimum :skip!).
        @test sol_cc.strategy[:Treat_p1].table[] === :treat
    end
end
