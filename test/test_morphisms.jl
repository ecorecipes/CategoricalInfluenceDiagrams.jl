using CategoricalInfluenceDiagrams: ACSetTransformation, is_natural

@testset "InfluenceDiagramMorphism and pushforward_utilities" begin
    id_fine = influence_diagram(:Weather => [:clear, :overcast, :drizzle, :storm],
                                :Forecast => [:sunny, :cloudy, :rainy, :severe],
                                :Umbrella => [:compact, :golf, :none],
                                :Coat => [:heavy, :light];
                                mechanisms=[:Forecast => :Weather],
                                decisions=[:Umbrella => :Forecast,
                                           :Coat => (:Forecast, :Umbrella)],
                                utilities=[:Comfort => (:Weather, :Umbrella),
                                           :Style => (:Coat,)],
                                precedence=[:Umbrella => :Coat])

    id_mid = influence_diagram(:Weather => [:dry, :light_rain, :heavy_rain],
                               :Forecast => [:clear, :wet, :severe],
                               :Umbrella => [:take, :none],
                               :Coat => [:heavy, :light];
                               mechanisms=[:Forecast => :Weather],
                               decisions=[:Umbrella => :Forecast,
                                          :Coat => (:Forecast, :Umbrella)],
                               utilities=[:Comfort => (:Weather, :Umbrella),
                                          :Style => (:Coat,)],
                               precedence=[:Umbrella => :Coat])

    id_coarse = influence_diagram(:Sky => [:dry, :wet],
                                  :Signal => [:clear, :wet],
                                  :Gear => [:take, :none],
                                  :Jacket => [:heavy, :light];
                                  mechanisms=[:Signal => :Sky],
                                  decisions=[:Gear => :Signal, :Jacket => (:Signal, :Gear)],
                                  utilities=[:Payoff => (:Gear, :Sky),
                                             :Cost => (:Jacket,)],
                                  precedence=[:Gear => :Jacket])

    f_states = Dict(:Weather => Dict(:clear => :dry, :overcast => :dry,
                                     :drizzle => :light_rain, :storm => :heavy_rain),
                    :Forecast => Dict(:sunny => :clear, :cloudy => :wet, :rainy => :wet,
                                      :severe => :severe),
                    :Umbrella => Dict(:compact => :take, :golf => :take, :none => :none))

    g_vmap = Dict(:Weather => :Sky, :Forecast => :Signal, :Umbrella => :Gear,
                  :Coat => :Jacket)
    g_states = Dict(:Weather => Dict(:dry => :dry, :light_rain => :wet,
                                     :heavy_rain => :wet),
                    :Forecast => Dict(:clear => :clear, :wet => :wet, :severe => :wet))
    g_dmap = Dict(:Umbrella => :Gear, :Coat => :Jacket)
    g_umap = Dict(:Comfort => :Payoff, :Style => :Cost)

    @testset "9-sort construction, identity, composition, and category laws" begin
        id_f = id_morphism(id_fine)
        id_m = id_morphism(id_mid)
        id_c = id_morphism(id_coarse)

        @test id_f isa InfluenceDiagramMorphism
        @test dom(id_f) == id_fine && codom(id_f) == id_fine
        @test is_valid_morphism(id_f)
        @test is_natural(id_f.structural_map)
        @test !is_state_coarsening(id_f)
        @test id_f == influence_diagram_morphism(id_fine, id_fine)
        @test hash(id_f) == hash(influence_diagram_morphism(id_fine, id_fine))
        @test occursin("InfluenceDiagramMorphism", sprint(show, id_f))

        f = influence_diagram_morphism(id_fine, id_mid; state_maps=f_states)
        g = influence_diagram_morphism(id_mid, id_coarse; variable_map=g_vmap,
                                       state_maps=g_states, decision_map=g_dmap,
                                       utility_map=g_umap)
        # Auto-inference of decision_map from variable_map when omitted!
        g_auto = influence_diagram_morphism(id_mid, id_coarse; variable_map=g_vmap,
                                            state_maps=g_states, utility_map=g_umap)
        @test g_auto == g

        h = influence_diagram_morphism(id_coarse, id_coarse;
                                       state_maps=Dict(:Sky => Dict(:dry => :wet,
                                                                    :wet => :dry)))

        @test is_valid_morphism(f) && is_valid_morphism(g) && is_valid_morphism(h)
        @test is_natural(f.structural_map) && is_natural(g.structural_map)
        @test is_state_coarsening(f)
        @test is_state_coarsening(g)
        @test !is_state_coarsening(h)

        # Unit laws and associativity across all 9 sorts.
        @test compose_morphisms(id_f, f) == f
        @test compose_morphisms(f, id_m) == f
        @test compose_morphisms(id_m, g) == g
        @test compose_morphisms(g, id_c) == g

        fg = compose_morphisms(f, g)
        gh = compose_morphisms(g, h)
        @test compose_morphisms(fg, h) == compose_morphisms(f, gh)
        @test compose(f, g, h) == compose_morphisms(fg, h)
        @test (f ⋅ g) == fg
        @test is_valid_morphism(fg)
        @test is_state_coarsening(fg)
        @test fg.decision_map == g_dmap
        @test fg.utility_map == g_umap
        @test fg.state_maps[:Weather] ==
              Dict(:clear => :dry, :overcast => :dry, :drizzle => :wet, :storm => :wet)
        @test fg.state_maps[:Umbrella] ==
              Dict(:compact => :take, :golf => :take, :none => :none)
    end

    @testset "9-sort structural validation and errors" begin
        # Missing InformationInput in codomain.
        no_info = influence_diagram(:Sky => [:dry, :wet], :Signal => [:clear, :wet],
                                    :Gear => [:take, :none], :Jacket => [:heavy, :light];
                                    mechanisms=[:Signal => :Sky],
                                    decisions=[:Gear => Symbol[],
                                               :Jacket => (:Signal, :Gear)],
                                    utilities=[:Payoff => (:Gear, :Sky),
                                               :Cost => (:Jacket,)],
                                    precedence=[:Gear => :Jacket])
        @test_throws ArgumentError influence_diagram_morphism(id_coarse, no_info)

        # Missing UtilityInput in codomain.
        no_uinput = influence_diagram(:Sky => [:dry, :wet], :Signal => [:clear, :wet],
                                      :Gear => [:take, :none], :Jacket => [:heavy, :light];
                                      mechanisms=[:Signal => :Sky],
                                      decisions=[:Gear => :Signal,
                                                 :Jacket => (:Signal, :Gear)],
                                      utilities=[:Payoff => (:Gear,), :Cost => (:Jacket,)],
                                      precedence=[:Gear => :Jacket])
        @test_throws ArgumentError influence_diagram_morphism(id_coarse, no_uinput)

        # Missing DecisionPrecedence in codomain.
        no_prec = influence_diagram(:Sky => [:dry, :wet], :Signal => [:clear, :wet],
                                    :Gear => [:take, :none], :Jacket => [:heavy, :light];
                                    mechanisms=[:Signal => :Sky],
                                    decisions=[:Gear => :Signal,
                                               :Jacket => (:Signal, :Gear)],
                                    utilities=[:Payoff => (:Gear, :Sky),
                                               :Cost => (:Jacket,)])
        @test_throws ArgumentError influence_diagram_morphism(id_coarse, no_prec)

        # Decision mapped to decision controlling wrong action variable.
        @test_throws ArgumentError influence_diagram_morphism(id_coarse, id_coarse;
                                                              decision_map=Dict(:Gear => :Jacket,
                                                                                :Jacket => :Gear))

        # Unknown decision / utility errors.
        @test_throws UnknownDecisionError influence_diagram_morphism(id_coarse, id_coarse;
                                                                     decision_map=Dict(:Nope => :Gear))
        @test_throws UnknownUtilityError influence_diagram_morphism(id_coarse, id_coarse;
                                                                    utility_map=Dict(:Nope => :Payoff))

        # Non-composable pair.
        @test_throws ArgumentError compose_morphisms(id_morphism(id_fine),
                                                     id_morphism(id_coarse))

        # Inner constructor rejects a non-natural 9-sort ACSetTransformation.
        s = unlabel_influence_diagram(id_coarse)
        bad_prec = ACSetTransformation((Variable=collect(1:4), State=collect(1:8),
                                        Mechanism=collect(1:2), Input=collect(1:1),
                                        Decision=[2, 1], InformationInput=collect(1:3),
                                        Utility=collect(1:2), UtilityInput=collect(1:3),
                                        DecisionPrecedence=collect(1:1)), s, s)
        @test !is_natural(bad_prec)
        @test_throws ArgumentError InfluenceDiagramMorphism(id_coarse, id_coarse, bad_prec,
                                                            Dict(v => v
                                                                 for v in
                                                                     variable_names(id_coarse)),
                                                            Dict(v => Dict(st => st
                                                                           for st in
                                                                               states(id_coarse,
                                                                                      v))
                                                                 for v in
                                                                     variable_names(id_coarse)),
                                                            Dict(:Gear => :Jacket,
                                                                 :Jacket => :Gear),
                                                            Dict(:Payoff => :Payoff,
                                                                 :Cost => :Cost))

        # Post-construction mutation makes is_valid_morphism return false.
        id_mut = deepcopy(id_coarse)
        m_mut = id_morphism(id_mut)
        @test is_valid_morphism(m_mut)
        add_utility!(id_mut, :Bonus; scope=[:Sky])
        @test !is_valid_morphism(m_mut)
    end

    @testset "pushforward_utilities: functoriality, permutation, weights, and Rationals" begin
        f = influence_diagram_morphism(id_fine, id_mid; state_maps=f_states)
        g = influence_diagram_morphism(id_mid, id_coarse; variable_map=g_vmap,
                                       state_maps=g_states, decision_map=g_dmap,
                                       utility_map=g_umap)
        fg = compose_morphisms(f, g)

        # Fiber-constant utilities (exact Rational): Payoff depends only on coarse (Sky, Gear)
        # Note id_coarse has Payoff scope (:Gear, :Sky) (swapped relative to (:Weather, :Umbrella)!).
        w_ax = axis(id_fine, :Weather)
        u_ax = axis(id_fine, :Umbrella)
        c_ax = axis(id_fine, :Coat)

        # Rows = Weather (:clear, :overcast | :drizzle, :storm), Cols = Umbrella (:compact, :golf | :none)
        comfort_tbl = Rational{Int}[20 20 100;
                                    20 20 100;
                                    70 70 -50;
                                    70 70 -50]
        style_tbl = Rational{Int}[-5, 0]
        utils_fine = Dict{Symbol,AbstractUtility}(:Comfort => TabularUtility([w_ax, u_ax],
                                                                             comfort_tbl),
                                                  :Style => TabularUtility([c_ax],
                                                                           style_tbl))

        # Exact functoriality: pushforward_utilities(g ∘ f, U) ≈ pushforward_utilities(g, pushforward_utilities(f, U))
        uf = pushforward_utilities(f, utils_fine)
        ugf_step = pushforward_utilities(g, uf)
        ugf_direct = pushforward_utilities(fg, utils_fine)

        @test Set(keys(ugf_direct)) == Set([:Payoff, :Cost])
        @test ugf_direct[:Payoff] == ugf_step[:Payoff]
        @test ugf_direct[:Cost] == ugf_step[:Cost]
        @test eltype(ugf_direct[:Payoff].table) <: Rational
        # Scope was swapped to (:Gear, :Sky): Payoff[:take, :dry] = 20, Payoff[:none, :dry] = 100,
        # Payoff[:take, :wet] = 70, Payoff[:none, :wet] = -50!
        @test scope(ugf_direct[:Payoff]) == [:Gear, :Sky]
        @test utility_value(ugf_direct[:Payoff], :take, :dry) == 20
        @test utility_value(ugf_direct[:Payoff], :none, :dry) == 100
        @test utility_value(ugf_direct[:Payoff], :take, :wet) == 70
        @test utility_value(ugf_direct[:Payoff], :none, :wet) == -50
        @test utility_value(ugf_direct[:Cost], :heavy) == -5
        @test utility_value(ugf_direct[:Cost], :light) == 0

        # Non-constant-on-fibers utility with explicit weights and FunctionUtility support.
        fn_util = FunctionUtility([:Weather, :Umbrella],
                                  (w, u) -> (w == :clear ? 10.0 :
                                             w == :overcast ? 30.0 :
                                             w == :drizzle ? 40.0 : 80.0) +
                                            (u == :compact ? 0.0 : u == :golf ? 4.0 : -10.0))
        u_nonconst = Dict{Symbol,AbstractUtility}(:Comfort => fn_util,
                                                  :Style => TabularUtility([c_ax],
                                                                           [-5.0, 0.0]))
        # Uniform fiber weights:
        # Weather :dry = avg(10, 30) = 20; :wet = avg(40, 80) = 60
        # Umbrella :take = avg(0, 4) = 2; :none = -10
        pu_unif = pushforward_utilities(fg, u_nonconst)
        @test utility_value(pu_unif[:Payoff], :take, :dry) ≈ 22.0
        @test utility_value(pu_unif[:Payoff], :none, :dry) ≈ 10.0
        @test utility_value(pu_unif[:Payoff], :take, :wet) ≈ 62.0
        @test utility_value(pu_unif[:Payoff], :none, :wet) ≈ 50.0

        # Weighted fiber averaging: 3:1 on clear:overcast => 0.75*10 + 0.25*30 = 15.0;
        # 1:3 on compact:golf => 0.25*0 + 0.75*4 = 3.0.
        wts = Dict(:Weather => Dict(:clear => 3, :overcast => 1, :drizzle => 1,
                                    :storm => 1),
                   :Umbrella => [1, 3, 1])
        pu_wt = pushforward_utilities(fg, u_nonconst; weights=wts)
        @test utility_value(pu_wt[:Payoff], :take, :dry) ≈ 18.0
        @test utility_value(pu_wt[:Payoff], :none, :dry) ≈ 5.0

        # End-to-end model pushforward (kernels + utilities) preserves expected utility!
        m_fine = InfluenceDiagramModel(id_fine)
        m_fine = bind_cpt(m_fine, :Weather => [0.2, 0.3, 0.25, 0.25])
        # Lumpable Forecast | Weather with respect to fg (clear/overcast -> dry; drizzle/storm -> wet)
        m_fine = bind_cpt(m_fine,
                          :Forecast => [0.8 0.1 0.05 0.05;
                                        0.8 0.05 0.1 0.05;
                                        0.1 0.3 0.3 0.3;
                                        0.1 0.2 0.3 0.4])
        m_fine = bind_utility(m_fine, :Comfort => utils_fine[:Comfort])
        m_fine = bind_utility(m_fine, :Style => utils_fine[:Style])

        ks_coarse = pushforward_kernels(fg, m_fine)
        us_coarse = pushforward_utilities(fg, m_fine)
        m_coarse = InfluenceDiagramModel(id_coarse)
        m_coarse = bind_kernel(m_coarse, :Sky => ks_coarse[:Sky])
        m_coarse = bind_kernel(m_coarse, :Signal => ks_coarse[:Signal])
        m_coarse = bind_utility(m_coarse, :Payoff => us_coarse[:Payoff])
        m_coarse = bind_utility(m_coarse, :Cost => us_coarse[:Cost])

        # A coarse strategy pulled back to fine has identical expected utility!
        σ_coarse = Strategy(:Gear => deterministic_policy(m_coarse, :Gear, [:none, :take]),
                            :Jacket => ConstantPolicy(:light))
        σ_fine = Strategy(:Umbrella => deterministic_policy(m_fine, :Umbrella,
                                                            [:none, :compact, :golf,
                                                             :compact]),
                          :Coat => ConstantPolicy(:light))
        @test expected_utility(m_coarse, σ_coarse) ≈ expected_utility(m_fine, σ_fine)
    end
end
