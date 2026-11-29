using Random: Xoshiro
using FiniteKernels: SpaceMismatchError

@testset "ThCopyDiscardCategory instance via RewardSpace" begin
    @testset "RewardSpace and RewardMorphism basics" begin
        SX = FiniteSpace(:X, [:a, :b])
        SY = FiniteSpace(:Y, [:u, :v, :w])

        RX = RewardSpace(SX)
        RY = RewardSpace(SY)
        @test RX isa AbstractCopyDiscardOb
        @test RX.space == SX
        @test FiniteSpace(RX) == SX
        @test RX == RewardSpace(:X, [:a, :b])
        @test hash(RX) == hash(RewardSpace(:X, [:a, :b]))
        @test size(RX) == (2,) && length(RX) == 2 && ndims(RX) == 1 && !isempty(RX)
        @test isempty(RewardSpace()) && RewardSpace() == munit(RewardSpace)
        @test occursin("RewardSpace", sprint(show, RX))

        # Convenience constructor RewardSpace(names, sizes)
        RS = RewardSpace([:A, :B], [2, 3])
        @test size(RS) == (2, 3) && length(RS) == 6 && ndims(RS) == 2
        @test axis_names(RS.space) == [:A, :B]
        @test labels(RS.space) == [[:s1, :s2], [:s1, :s2, :s3]]
        @test_throws ArgumentError RewardSpace([:A, :B], [2])
        @test_throws ArgumentError RewardSpace([:A], [0])

        # Tensor of RewardSpaces
        RXY = otimes(RX, RY)
        @test RXY == RX ⊗ RY == RewardSpace(tensor_space(SX, SY))
        @test otimes(RX, RY, RX) == RewardSpace(tensor_space(SX, SY, SX))

        # RewardKernel and RewardMorphism subtype AbstractCopyDiscardHom
        rng = Xoshiro(2026)
        K = random_kernel(rng, SX, SY)
        W = randn(rng, size(K.table))
        rk = RewardKernel(K, W)
        rm = RewardMorphism(rk)
        @test rk isa AbstractCopyDiscardHom
        @test rm isa AbstractCopyDiscardHom
        @test RewardKernel(rm) == rk
        @test rm == RewardMorphism(K, W)
        @test hash(rm) == hash(RewardMorphism(K, copy(W)))
        @test dom(rm) == RX && codom(rm) == RY
        # Existing RewardKernel dom/codom stays FiniteSpace (non-breaking!).
        @test dom(rk) == SX && codom(rk) == SY
        @test kernel(rm) == K && reward(rm) == W && reward_matrix(rm) == reward_matrix(rk)
        @test occursin("RewardMorphism", sprint(show, rm))
    end

    @testset "ThCopyDiscardCategory axioms via MarkovCategories.copy_discard_laws" begin
        rng = Xoshiro(77)
        SX = FiniteSpace(:X, [:x0, :x1])
        SY = FiniteSpace(:Y, [:y0, :y1, :y2])
        SZ = FiniteSpace(:Z, [:z0, :z1])
        SW = FiniteSpace(:W, [:w0, :w1, :w2])
        RX, RY = RewardSpace(SX), RewardSpace(SY)

        # Object-level copy-discard laws on RewardSpace
        obj_res = copy_discard_laws(RX, RY)
        @test obj_res.all_passed
        @test obj_res.braid_involution
        @test obj_res.coassociativity
        @test obj_res.left_counit && obj_res.right_counit
        @test obj_res.cocommutativity
        @test obj_res.copy_coherence && obj_res.delete_coherence

        # Nonzero-reward morphisms
        rand_rk(A, B) = begin
            K = random_kernel(rng, A, B)
            RewardKernel(K, 1.0 .+ rand(rng, Float64, size(K.table))) # strictly positive rewards!
        end
        f_rk = rand_rk(SX, SY)
        g_rk = rand_rk(SY, SZ)
        h_rk = rand_rk(SZ, SW)
        f2_rk = rand_rk(SZ, SW)
        g2_rk = rand_rk(SW, SX)

        f, g, h, f2, g2 = map(RewardMorphism, (f_rk, g_rk, h_rk, f2_rk, g2_rk))

        # Full 5-morphism copy-discard laws (check_markov=false) pass!
        laws_mor = copy_discard_laws(f, g, h, f2, g2; check_markov=false)
        @test laws_mor.all_passed
        @test laws_mor.associativity && laws_mor.left_unit && laws_mor.right_unit
        @test laws_mor.monoidal_unit && laws_mor.monoidal_associativity
        @test laws_mor.braid_involution && laws_mor.braid_naturality && laws_mor.interchange
        @test laws_mor.coassociativity && laws_mor.left_counit && laws_mor.right_counit
        @test laws_mor.cocommutativity && laws_mor.copy_coherence &&
              laws_mor.delete_coherence

        # Also works directly on bare RewardKernels!
        laws_rk = copy_discard_laws(f_rk, g_rk, h_rk, f2_rk, g2_rk; check_markov=false)
        @test laws_rk.all_passed

        # Genuine copy-discard category that is NOT a Markov category:
        # discard_naturality FAILS when reward is nonzero!
        markov_mor = copy_discard_laws(f, g, h; check_markov=true)
        @test !markov_mor.discard_naturality
        @test !markov_mor.all_passed
        @test markov_mor.associativity && markov_mor.interchange &&
              markov_mor.copy_coherence

        markov_rk = copy_discard_laws(f_rk, g_rk, h_rk; check_markov=true)
        @test !markov_rk.discard_naturality
        @test !markov_rk.all_passed

        # Zero-reward morphisms DO satisfy discard_naturality (embedding of FinStoch).
        fz = RewardMorphism(kernel(f_rk))
        gz = RewardMorphism(kernel(g_rk))
        hz = RewardMorphism(kernel(h_rk))
        @test copy_discard_laws(fz, gz, hz; check_markov=true).discard_naturality
        @test copy_discard_laws(fz, gz, hz; check_markov=true).all_passed

        # Unicode aliases (⋅, ⊗, Δ, ◊, σ) and n-ary folds on RewardSpace / RewardMorphism.
        @test (f ⋅ g) ≈ compose(f, g)
        @test compose(f, g, h) ≈ compose(compose(f, g), h)
        @test (f ⊗ g) ≈ otimes(f, g)
        @test otimes(f, g, h) ≈ otimes(otimes(f, g), h)
        @test Δ(RX) == mcopy(RX) && ◊(RX) == delete(RX) && σ(RX, RY) == braid(RX, RY)
    end

    @testset "evaluate_reward on FreeMarkovCategory expressions" begin
        rng = Xoshiro(99)
        SX = FiniteSpace(:X, [:x0, :x1])
        SY = FiniteSpace(:Y, [:y0, :y1, :y2])
        SZ = FiniteSpace(:Z, [:z0, :z1])
        kf = random_kernel(rng, SX, SY)
        kg = random_kernel(rng, SY, SZ)
        kh = random_kernel(rng, SX, SZ)
        rf = RewardKernel(kf, 2.0 .+ rand(rng, Float64, size(kf.table)))
        rg = RewardKernel(kg, -1.0 .+ rand(rng, Float64, size(kg.table)))
        rh = RewardKernel(kh, 0.5 .+ rand(rng, Float64, size(kh.table)))

        X, Y, Z = Ob(FreeMarkovCategory, :X, :Y, :Z)
        I_ob = munit(FreeMarkovCategory.Ob)
        ef = Hom(:f, X, Y)
        eg = Hom(:g, Y, Z)
        eh = Hom(:h, X, Z)

        env = Dict(:X => RewardSpace(SX), :Y => SY, :Z => RewardSpace(SZ), :f => rf,
                   :g => RewardMorphism(rg), :h => rh)

        # Objects
        @test evaluate_reward(X, env) == RewardSpace(SX)
        @test evaluate_reward(otimes(X, Y), env) == RewardSpace(tensor_space(SX, SY))
        @test evaluate_reward(I_ob, env) == munit(RewardSpace)

        # Composition, tensor, fan-out, structural morphisms
        @test evaluate_reward(compose(ef, eg), env) ≈ compose(rf, rg)
        @test evaluate_reward(otimes(ef, eg), env) ≈ otimes(rf, rg)
        fanout = compose(mcopy(X), otimes(ef, eh))
        @test evaluate_reward(fanout, env) ≈
              compose(copy_reward_kernel(SX), otimes(rf, rh))
        @test evaluate_reward(id(X), env) ≈ identity_reward_kernel(SX)
        @test evaluate_reward(braid(X, Y), env) ≈ swap_reward_kernel(SX, SY)

        # Discard preserves expected reward earned upstream!
        disc_f = evaluate_reward(compose(ef, delete(Y)), env)
        @test disc_f ≈ compose(rf, discard_reward_kernel(SY))
        @test !(disc_f ≈ discard_reward_kernel(SX))
        @test vec(reward(disc_f)) ≈ vec(sum(reward_matrix(rf); dims=1))

        # Zero-reward FiniteKernel bindings match FinStoch `evaluate` lifted to RewardKernel.
        env_zero = Dict(:X => SX, :Y => SY, :Z => SZ, :f => kf, :g => kg, :h => kh)
        @test evaluate_reward(fanout, env_zero) ≈ RewardKernel(evaluate(fanout, env_zero))
        @test evaluate_reward(compose(ef, delete(Y)), env_zero) ≈ discard_reward_kernel(SX)

        # Expression-keyed environment disambiguates shared Symbol between Ob and Hom.
        self_hom = Hom(:X, X, X)
        rxx = RewardKernel(random_kernel(rng, SX, SX), ones(2, 2))
        @test_throws ArgumentError evaluate_reward(self_hom, Dict(:X => SX))
        @test evaluate_reward(self_hom, Dict{Any,Any}(X => SX, self_hom => rxx)) ≈ rxx

        # Error cases
        @test_throws UnboundGeneratorError evaluate_reward(compose(ef, eg),
                                                           Dict(:X => SX, :Y => SY,
                                                                :f => rf))
        @test_throws ArgumentError evaluate_reward(X, Dict(:X => rf))
        @test_throws ArgumentError evaluate_reward(ef, Dict(:X => SX, :Y => SY, :f => SX))
        wrong_dom = RewardKernel(random_kernel(rng, SZ, SY), zeros(3, 2))
        @test_throws SpaceMismatchError evaluate_reward(ef,
                                                        Dict(:X => SX, :Y => SY,
                                                             :f => wrong_dom))
    end
end
