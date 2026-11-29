"""
`ThCopyDiscardCategory` instance for reward kernels via [`RewardSpace`](@ref) and
[`RewardMorphism`](@ref), together with symbolic evaluation ([`evaluate_reward`](@ref))
of `FreeMarkovCategory` / copy-discard expressions into [`RewardKernel`](@ref)s.

`RewardKernel` forms a symmetric monoidal category with a coherent commutative comonoid
(`mcopy`/`Δ`, `delete`/`◊`) on every object — a genuine copy-discard category
(`ThCopyDiscardCategory`) — in which discarding is **not** natural:
`compose(f, delete(Y))` preserves the expected reward earned by `f` and equals
`delete(X)` only when `f` carries zero expected reward. Wrapping objects in
[`RewardSpace`](@ref) (`<: AbstractCopyDiscardOb`) and morphisms in
[`RewardMorphism`](@ref) (`<: AbstractCopyDiscardHom`) registers an
`@instance ThCopyDiscardCategory{RewardSpace, RewardMorphism}` without colliding with
**FinStoch** (`@instance ThMarkovCategory{FiniteSpace, FiniteKernel}`) or breaking
`dom(::RewardKernel)::FiniteSpace`.
"""

# RewardSpace (object wrapper)
##############################

"""
    RewardSpace(space::FiniteSpace)
    RewardSpace()
    RewardSpace(a::FiniteAxis)
    RewardSpace(axes::AbstractVector{FiniteAxis})
    RewardSpace(name::Symbol, labels::AbstractVector{Symbol})
    RewardSpace(names::AbstractVector{Symbol}, sizes::AbstractVector{<:Integer})

An object of the copy-discard category of reward kernels (`ThCopyDiscardCategory`),
wrapping a `FiniteSpace` under `AbstractCopyDiscardOb` so that `id`, `mcopy`, `delete`,
`braid` and `munit` dispatch to reward morphisms without colliding with **FinStoch**'s
`ThMarkovCategory{FiniteSpace, FiniteKernel}` instance.

The two-vector convenience constructor `RewardSpace(names, sizes)` builds axes named
`names[i]` with states `[:s1, …, :s{sizes[i]}]`.
"""
struct RewardSpace <: AbstractCopyDiscardOb
    space::FiniteSpace
end

RewardSpace() = RewardSpace(FiniteSpace())
RewardSpace(a::FiniteAxis) = RewardSpace(FiniteSpace(a))
RewardSpace(axes::AbstractVector{FiniteAxis}) = RewardSpace(FiniteSpace(axes))
function RewardSpace(name::Symbol, labels::AbstractVector{Symbol})
    return RewardSpace(FiniteSpace(name, labels))
end
function RewardSpace(names::AbstractVector{Symbol}, sizes::AbstractVector{<:Integer})
    length(names) == length(sizes) ||
        throw(ArgumentError("RewardSpace: names (length $(length(names))) and sizes (length $(length(sizes))) must have equal length"))
    axes = FiniteAxis[]
    for (n, k) in zip(names, sizes)
        k >= 1 ||
            throw(ArgumentError("RewardSpace: size for :$n must be positive, got $k"))
        push!(axes, FiniteAxis(n, Symbol[Symbol(:s, i) for i in 1:Int(k)]))
    end
    return RewardSpace(FiniteSpace(axes))
end

Base.:(==)(a::RewardSpace, b::RewardSpace) = a.space == b.space
Base.hash(a::RewardSpace, h::UInt) = hash(a.space, hash(:RewardSpace, h))
Base.size(a::RewardSpace) = size(a.space)
Base.length(a::RewardSpace) = length(a.space)
Base.ndims(a::RewardSpace) = ndims(a.space)
Base.isempty(a::RewardSpace) = isempty(a.space)
Base.show(io::IO, a::RewardSpace) = print(io, "RewardSpace(", axis_names(a.space), ")")

FiniteKernels.FiniteSpace(a::RewardSpace) = a.space

# RewardMorphism (typed morphism wrapper for ThCopyDiscardCategory)
###################################################################

"""
    RewardMorphism(r::RewardKernel)
    RewardMorphism(K::FiniteKernel, W::AbstractArray{<:Real})
    RewardMorphism(K::FiniteKernel)

A morphism `dom::RewardSpace → codom::RewardSpace` of the registered
`@instance ThCopyDiscardCategory{RewardSpace, RewardMorphism}` wrapping a
[`RewardKernel`](@ref).

`RewardKernel` itself subtypes `AbstractCopyDiscardHom` and keeps
`dom(::RewardKernel)::FiniteSpace` for compatibility with the existing semantics API;
`RewardMorphism` provides the exact `RewardSpace`-typed `dom`/`codom` expected by
`MarkovCategories.copy_discard_laws` and Catlab's `functor` evaluation. Convert back with
`RewardKernel(m)`.
"""
struct RewardMorphism <: AbstractCopyDiscardHom
    kernel::RewardKernel
end

function RewardMorphism(K::FiniteKernel, W::AbstractArray{<:Real})
    return RewardMorphism(RewardKernel(K, W))
end
RewardMorphism(K::FiniteKernel) = RewardMorphism(RewardKernel(K))
RewardKernel(m::RewardMorphism) = m.kernel

kernel(m::RewardMorphism) = kernel(m.kernel)
reward(m::RewardMorphism) = reward(m.kernel)
reward_matrix(m::RewardMorphism) = reward_matrix(m.kernel)

Base.:(==)(a::RewardMorphism, b::RewardMorphism) = a.kernel == b.kernel
Base.hash(m::RewardMorphism, h::UInt) = hash(m.kernel, hash(:RewardMorphism, h))
function Base.isapprox(a::RewardMorphism, b::RewardMorphism; kw...)
    return isapprox(a.kernel, b.kernel; kw...)
end
function Base.show(io::IO, m::RewardMorphism)
    return print(io, "RewardMorphism(", axis_names(dom(m.kernel)), " → ",
                 axis_names(codom(m.kernel)), ")")
end

# ThCopyDiscardCategory instance
################################

# Register RewardSpace / RewardMorphism as a Catlab/GATlab model of ThCopyDiscardCategory
# (ThMonoidalCategoryWithDiagonals), matching MarkovCategories' FinStoch instance.
@instance ThCopyDiscardCategory{RewardSpace,RewardMorphism} begin
    dom(f::RewardMorphism) = RewardSpace(dom(f.kernel))
    codom(f::RewardMorphism) = RewardSpace(codom(f.kernel))

    id(X::RewardSpace) = RewardMorphism(identity_reward_kernel(X.space))
    compose(f::RewardMorphism, g::RewardMorphism) = RewardMorphism(compose(f.kernel,
                                                                           g.kernel))

    otimes(X::RewardSpace, Y::RewardSpace) = RewardSpace(tensor_space(X.space, Y.space))
    otimes(f::RewardMorphism, g::RewardMorphism) = RewardMorphism(otimes(f.kernel,
                                                                         g.kernel))
    munit(::Type{RewardSpace}) = RewardSpace(FiniteSpace())

    braid(X::RewardSpace, Y::RewardSpace) = RewardMorphism(swap_reward_kernel(X.space,
                                                                              Y.space))
    mcopy(X::RewardSpace) = RewardMorphism(copy_reward_kernel(X.space))
    delete(X::RewardSpace) = RewardMorphism(discard_reward_kernel(X.space))
end

function compose(f::RewardMorphism, g::RewardMorphism, hs::RewardMorphism...)
    return compose(compose(f, g), hs...)
end
function otimes(f::RewardMorphism, g::RewardMorphism, hs::RewardMorphism...)
    return otimes(otimes(f, g), hs...)
end
function otimes(X::RewardSpace, Y::RewardSpace, Zs::RewardSpace...)
    return otimes(otimes(X, Y), Zs...)
end

# Forward `MarkovCategories.copy_discard_laws` on raw `RewardKernel`s through
# `RewardMorphism` so callers can pass either `RewardKernel` or `RewardMorphism` directly.
function copy_discard_laws(f::RewardKernel, g::RewardKernel, h::RewardKernel,
                           f2::RewardKernel, g2::RewardKernel; atol::Real=1e-10,
                           check_markov::Bool=false)
    return copy_discard_laws(RewardMorphism(f), RewardMorphism(g), RewardMorphism(h),
                             RewardMorphism(f2), RewardMorphism(g2); atol=atol,
                             check_markov=check_markov)
end

function copy_discard_laws(f::RewardKernel, g::RewardKernel, h::RewardKernel;
                           atol::Real=1e-10, check_markov::Bool=false)
    return copy_discard_laws(RewardMorphism(f), RewardMorphism(g), RewardMorphism(h);
                             atol=atol, check_markov=check_markov)
end

# Symbolic evaluation into RewardKernel
#######################################

function _lookup_reward_gen(env::AbstractDict{Symbol}, e)
    name = first(e)
    return haskey(env, name) ? env[name] : throw(UnboundGeneratorError(name))
end

function _lookup_reward_gen(env::AbstractDict, e)
    return haskey(env, e) ? env[e] : throw(UnboundGeneratorError(first(e)))
end

function _reward_gen_hint(env::AbstractDict{Symbol}, name)
    return " (if an object and a morphism share the name $(repr(name)), key `env` by generator expressions instead of Symbols)"
end
_reward_gen_hint(::AbstractDict, _) = ""

function _evaluate_reward(expr::GATExpr, env::AbstractDict)
    function lookup_ob(e)
        val = _lookup_reward_gen(env, e)
        if val isa RewardSpace
            return val
        elseif val isa FiniteSpace
            return RewardSpace(val)
        end
        throw(ArgumentError("object generator $(repr(first(e))) must be bound to a RewardSpace or FiniteSpace, got $(typeof(val))" *
                            _reward_gen_hint(env, first(e))))
    end
    function eval_ob(ob_expr)
        return functor((RewardSpace, RewardMorphism), ob_expr;
                       terms=Dict(:Ob => lookup_ob))
    end
    function lookup_hom(e)
        val = _lookup_reward_gen(env, e)
        mor = if val isa RewardMorphism
            val
        elseif val isa RewardKernel
            RewardMorphism(val)
        elseif val isa FiniteKernel
            RewardMorphism(RewardKernel(val))
        else
            throw(ArgumentError("morphism generator $(repr(first(e))) must be bound to a RewardKernel, RewardMorphism, or FiniteKernel, got $(typeof(val))" *
                                _reward_gen_hint(env, first(e))))
        end
        expected_dom = eval_ob(dom(e))
        dom(mor) == expected_dom ||
            throw(SpaceMismatchError(:evaluate_reward, expected_dom.space, dom(mor).space))
        expected_codom = eval_ob(codom(e))
        codom(mor) == expected_codom ||
            throw(SpaceMismatchError(:evaluate_reward, expected_codom.space,
                                     codom(mor).space))
        return mor
    end
    return functor((RewardSpace, RewardMorphism), expr;
                   terms=Dict(:Ob => lookup_ob, :Hom => lookup_hom))
end

"""
    evaluate_reward(expr, env::AbstractDict) -> RewardKernel or RewardSpace

Evaluate a `FreeMarkovCategory` (copy-discard) expression in the
`ThCopyDiscardCategory{RewardSpace, RewardMorphism}` model by the structure-preserving
functor determined by `env`.

- Object generators may be bound to [`RewardSpace`](@ref) or `FiniteSpace` values (wrapped
  automatically as `RewardSpace`).
- Morphism generators may be bound to [`RewardKernel`](@ref), [`RewardMorphism`](@ref),
  or `FiniteKernel` values (lifted automatically with zero reward).
- Keys may be generator expressions or their `Symbol` names.

Returns a [`RewardKernel`](@ref) for morphism expressions and a [`RewardSpace`](@ref) for
object expressions. Unlike `MarkovCategories.evaluate`, discarding an output preserves any
reward earned upstream: `evaluate_reward(compose(f, delete(Y)), env)` retains the expected
reward of `f`. Throws `UnboundGeneratorError`, `ArgumentError`, or `SpaceMismatchError` on
missing, ill-typed, or domain/codomain-mismatched bindings.
"""
evaluate_reward(expr::HomExpr, env::AbstractDict) = RewardKernel(_evaluate_reward(expr,
                                                                                  env))
function evaluate_reward(expr::HomExpr, env::AbstractDict{Symbol})
    return RewardKernel(_evaluate_reward(expr, env))
end
evaluate_reward(expr::ObExpr, env::AbstractDict) = _evaluate_reward(expr, env)
evaluate_reward(expr::ObExpr, env::AbstractDict{Symbol}) = _evaluate_reward(expr, env)
