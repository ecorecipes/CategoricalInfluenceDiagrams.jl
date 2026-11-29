"""
First-class morphisms between influence diagrams ([`InfluenceDiagramMorphism`](@ref))
validated across all nine sorts of [`SchInfluenceDiagramStruct`](@ref), together with
functorial kernel pushforward (`pushforward_kernels`) and utility coarsening/relabeling
([`pushforward_utilities`](@ref)).
"""

const _ID_STRUCT_OBS = (:Variable, :State, :Mechanism, :Input, :Decision,
                        :InformationInput, :Utility, :UtilityInput, :DecisionPrecedence)

function _id_morphism_validation_error(dom_diagram::InfluenceDiagram,
                                       codom_diagram::InfluenceDiagram,
                                       structural_map::ACSetTransformation,
                                       variable_map::AbstractDict{Symbol,Symbol},
                                       state_maps::AbstractDict{Symbol,
                                                                <:AbstractDict{Symbol,
                                                                               Symbol}},
                                       decision_map::AbstractDict{Symbol,Symbol},
                                       utility_map::AbstractDict{Symbol,Symbol})
    dom(structural_map) == unlabel_influence_diagram(dom_diagram) ||
        return "dom(structural_map) does not match unlabel_influence_diagram(dom_diagram)"
    codom(structural_map) == unlabel_influence_diagram(codom_diagram) ||
        return "codom(structural_map) does not match unlabel_influence_diagram(codom_diagram)"
    bn_err = _bn_morphism_validation_error(dom_diagram, codom_diagram, structural_map,
                                           variable_map, state_maps;
                                           check_dom_codom=false)
    bn_err === nothing || return bn_err

    d_comp = _comp_vec(structural_map, :Decision)
    dom_dnames = decision_names(dom_diagram)
    allunique(dom_dnames) || return "dom_diagram must have unique decision names"
    Set(keys(decision_map)) == Set(dom_dnames) ||
        return "decision_map keys do not match domain decisions"
    nD_cod = nparts(codom_diagram, :Decision)
    for d in parts(dom_diagram, :Decision)
        dname = decision_name(dom_diagram, d)
        d2 = d_comp[d]
        (1 <= d2 <= nD_cod) || return "decision component out of range for :$dname"
        d2name = decision_name(codom_diagram, d2)
        decision_map[dname] == d2name ||
            return "decision_map[:$dname] = :$(decision_map[dname]) disagrees with structural_map (:$d2name)"
    end

    u_comp = _comp_vec(structural_map, :Utility)
    dom_unames = utility_names(dom_diagram)
    allunique(dom_unames) || return "dom_diagram must have unique utility names"
    Set(keys(utility_map)) == Set(dom_unames) ||
        return "utility_map keys do not match domain utilities"
    nU_cod = nparts(codom_diagram, :Utility)
    for u in parts(dom_diagram, :Utility)
        uname = utility_name(dom_diagram, u)
        u2 = u_comp[u]
        (1 <= u2 <= nU_cod) || return "utility component out of range for :$uname"
        u2name = utility_name(codom_diagram, u2)
        utility_map[uname] == u2name ||
            return "utility_map[:$uname] = :$(utility_map[uname]) disagrees with structural_map (:$u2name)"
    end

    return nothing
end

# InfluenceDiagramMorphism
##########################

"""
    InfluenceDiagramMorphism(dom_diagram, codom_diagram, structural_map, variable_map,
                             state_maps, decision_map, utility_map)

A structure-preserving morphism `dom_diagram → codom_diagram` between two
`InfluenceDiagram`s, wrapping:

- `dom_diagram::InfluenceDiagram` and `codom_diagram::InfluenceDiagram`: domain and
  codomain influence diagrams;
- `structural_map::ACSetTransformation`: a natural transformation across all nine sorts of
  [`SchInfluenceDiagramStruct`](@ref) (`Variable`, `State`, `Mechanism`, `Input`,
  `Decision`, `InformationInput`, `Utility`, `UtilityInput`, `DecisionPrecedence`),
  validated with `is_natural(structural_map)` at construction;
- `variable_map::Dict{Symbol,Symbol}` and `state_maps::Dict{Symbol,Dict{Symbol,Symbol}}`:
  variable and state mappings (supporting renamings, embeddings, and surjective state
  coarsenings `S_X ↠ S_Y`);
- `decision_map::Dict{Symbol,Symbol}` and `utility_map::Dict{Symbol,Symbol}`: decision and
  utility name mappings.

Build instances with [`influence_diagram_morphism`](@ref) and `id_morphism`, compose with
`compose_morphisms` (or `compose`), test coarsenings with `is_state_coarsening`, and push
kernels and utilities forward with `pushforward_kernels` and
[`pushforward_utilities`](@ref).
"""
struct InfluenceDiagramMorphism{T<:ACSetTransformation}
    dom_diagram::InfluenceDiagram
    codom_diagram::InfluenceDiagram
    structural_map::T
    variable_map::Dict{Symbol,Symbol}
    state_maps::Dict{Symbol,Dict{Symbol,Symbol}}
    decision_map::Dict{Symbol,Symbol}
    utility_map::Dict{Symbol,Symbol}
    function InfluenceDiagramMorphism(dom_diagram::InfluenceDiagram,
                                      codom_diagram::InfluenceDiagram, structural_map::T,
                                      variable_map::AbstractDict{Symbol,Symbol},
                                      state_maps::AbstractDict{Symbol,
                                                               <:AbstractDict{Symbol,
                                                                              Symbol}},
                                      decision_map::AbstractDict{Symbol,Symbol},
                                      utility_map::AbstractDict{Symbol,Symbol}) where {T<:ACSetTransformation}
        vmap = Dict{Symbol,Symbol}(variable_map)
        smaps = Dict{Symbol,Dict{Symbol,Symbol}}(k => Dict{Symbol,Symbol}(v)
                                                 for (k, v) in state_maps)
        dmap = Dict{Symbol,Symbol}(decision_map)
        umap = Dict{Symbol,Symbol}(utility_map)
        err = _id_morphism_validation_error(dom_diagram, codom_diagram, structural_map,
                                            vmap, smaps, dmap, umap)
        err === nothing || throw(ArgumentError("InfluenceDiagramMorphism: $err"))
        return new{T}(dom_diagram, codom_diagram, structural_map, vmap, smaps, dmap, umap)
    end
end

dom(m::InfluenceDiagramMorphism) = m.dom_diagram
codom(m::InfluenceDiagramMorphism) = m.codom_diagram

function Base.:(==)(a::InfluenceDiagramMorphism, b::InfluenceDiagramMorphism)
    return a.dom_diagram == b.dom_diagram && a.codom_diagram == b.codom_diagram &&
           _struct_components(a.structural_map, _ID_STRUCT_OBS) ==
           _struct_components(b.structural_map, _ID_STRUCT_OBS) &&
           a.variable_map == b.variable_map && a.state_maps == b.state_maps &&
           a.decision_map == b.decision_map && a.utility_map == b.utility_map
end

function Base.hash(m::InfluenceDiagramMorphism, h::UInt)
    return hash(m.utility_map,
                hash(m.decision_map,
                     hash(m.state_maps,
                          hash(m.variable_map,
                               hash(_struct_components(m.structural_map, _ID_STRUCT_OBS),
                                    hash(m.codom_diagram,
                                         hash(m.dom_diagram,
                                              hash(:InfluenceDiagramMorphism, h))))))))
end

function Base.show(io::IO, m::InfluenceDiagramMorphism)
    return print(io, "InfluenceDiagramMorphism(", nparts(m.dom_diagram, :Variable),
                 " vars, ", nparts(m.dom_diagram, :Decision), " decs, ",
                 nparts(m.dom_diagram, :Utility), " utils -> ",
                 nparts(m.codom_diagram, :Variable), " vars, ",
                 nparts(m.codom_diagram, :Decision), " decs, ",
                 nparts(m.codom_diagram, :Utility), " utils)")
end

"""
    influence_diagram_morphism(src::InfluenceDiagram, dst::InfluenceDiagram;
                               variable_map = nothing, state_maps = nothing,
                               decision_map = nothing, utility_map = nothing) -> InfluenceDiagramMorphism

Build and validate an [`InfluenceDiagramMorphism`](@ref) `src → dst` across all nine sorts
of [`SchInfluenceDiagramStruct`](@ref) (`Variable`, `State`, `Mechanism`, `Input`,
`Decision`, `InformationInput`, `Utility`, `UtilityInput`, `DecisionPrecedence`).

- `variable_map` and `state_maps` behave as in `bayesnet_morphism`.
- `decision_map` maps domain decision names to codomain decision names; when omitted, each
  decision automatically maps to the unique codomain decision controlling its mapped action
  variable.
- `utility_map` maps domain utility names to codomain utility names; omitted utilities
  default to the codomain utility of the same name.

Throws `ArgumentError`, `UnknownVariableError`, `UnknownStateError`,
`UnknownDecisionError`, or `UnknownUtilityError` if no natural 9-sort transformation exists.
"""
function influence_diagram_morphism(src::InfluenceDiagram, dst::InfluenceDiagram;
                                    variable_map=nothing, state_maps=nothing,
                                    decision_map=nothing, utility_map=nothing)
    what = "influence_diagram_morphism"
    v_comp, s_comp, m_comp, i_comp, vmap_dict, smaps_dict = _build_bn_morphism_maps(src,
                                                                                    dst;
                                                                                    variable_map=variable_map,
                                                                                    state_maps=state_maps,
                                                                                    what=what)

    allunique(decision_names(src)) ||
        throw(ArgumentError("$what: domain diagram must have unique decision names"))
    allunique(decision_names(dst)) ||
        throw(ArgumentError("$what: codomain diagram must have unique decision names"))
    allunique(utility_names(src)) ||
        throw(ArgumentError("$what: domain diagram must have unique utility names"))
    allunique(utility_names(dst)) ||
        throw(ArgumentError("$what: codomain diagram must have unique utility names"))

    raw_dmap = _normalize_symbol_pairs(decision_map, "$what decision_map")
    for (k, v) in raw_dmap
        decision_id(src, k)
        decision_id(dst, v)
    end
    raw_umap = _normalize_symbol_pairs(utility_map, "$what utility_map")
    for (k, v) in raw_umap
        utility_id(src, k)
        utility_id(dst, v)
    end

    # 5. Decision
    nD = nparts(src, :Decision)
    d_comp = Vector{Int}(undef, nD)
    dmap_dict = Dict{Symbol,Symbol}()
    for d in 1:nD
        dname = decision_name(src, d)
        av = decision_variable(src, d)
        w = v_comp[av]
        if haskey(raw_dmap, dname)
            did = decision_id(dst, raw_dmap[dname])
            decision_variable(dst, did) == w ||
                throw(ArgumentError("$what: decision :$dname controls :$(variable_name(src, av)) (mapped to :$(variable_name(dst, w))), incompatible with codomain decision :$(raw_dmap[dname]) controlling :$(variable_name(dst, decision_variable(dst, did)))"))
            d_comp[d] = did
        else
            cands = collect(Int, incident(dst, w, :decision_variable))
            isempty(cands) &&
                throw(ArgumentError("$what: decision :$dname has no decision controlling :$(variable_name(dst, w)) in codomain"))
            if length(cands) == 1
                d_comp[d] = only(cands)
            else
                matched = filter(c -> decision_name(dst, c) == dname, cands)
                length(matched) == 1 ||
                    throw(ArgumentError("$what: codomain variable :$(variable_name(dst, w)) has multiple decisions; specify decision_map explicitly"))
                d_comp[d] = only(matched)
            end
        end
        dmap_dict[dname] = decision_name(dst, d_comp[d])
    end

    # 6. InformationInput
    nInfo = nparts(src, :InformationInput)
    info_comp = Vector{Int}(undef, nInfo)
    grouped_info = Dict{Tuple{Int,Int},Vector{Int}}()
    for e in 1:nInfo
        d = subpart(src, e, :information_decision)
        sv = subpart(src, e, :information_variable)
        push!(get!(grouped_info, (d, sv), Int[]), e)
    end
    for ((d, sv), es) in grouped_info
        td = d_comp[d]
        tsv = v_comp[sv]
        cands = Int[e2
                    for e2 in incident(dst, td, :information_decision)
                    if subpart(dst, e2, :information_variable) == tsv]
        desc = "information edge :$(variable_name(src, sv)) -> :$(decision_name(src, d)) " *
               "(mapped to :$(variable_name(dst, tsv)) -> :$(decision_name(dst, td)))"
        matched = _match_edge_component(es, cands,
                                        e -> subpart(src, e, :information_position),
                                        e -> subpart(dst, e, :information_position), what,
                                        desc)
        for (e, e2) in zip(es, matched)
            info_comp[e] = e2
        end
    end

    # 7. Utility
    nU = nparts(src, :Utility)
    u_comp = Vector{Int}(undef, nU)
    umap_dict = Dict{Symbol,Symbol}()
    dst_unames = Set(utility_names(dst))
    for u in 1:nU
        uname = utility_name(src, u)
        target_uname = if haskey(raw_umap, uname)
            raw_umap[uname]
        elseif uname in dst_unames
            uname
        else
            throw(ArgumentError("$what: utility :$uname is not in utility_map and absent from codomain"))
        end
        uid = utility_id(dst, target_uname)
        u_comp[u] = uid
        umap_dict[uname] = target_uname
    end

    # 8. UtilityInput
    nUI = nparts(src, :UtilityInput)
    ui_comp = Vector{Int}(undef, nUI)
    grouped_ui = Dict{Tuple{Int,Int},Vector{Int}}()
    for e in 1:nUI
        u = subpart(src, e, :utility_node)
        sv = subpart(src, e, :utility_variable)
        push!(get!(grouped_ui, (u, sv), Int[]), e)
    end
    for ((u, sv), es) in grouped_ui
        tu = u_comp[u]
        tsv = v_comp[sv]
        cands = Int[e2
                    for e2 in incident(dst, tu, :utility_node)
                    if subpart(dst, e2, :utility_variable) == tsv]
        desc = "utility edge :$(variable_name(src, sv)) -> :$(utility_name(src, u)) " *
               "(mapped to :$(variable_name(dst, tsv)) -> :$(utility_name(dst, tu)))"
        matched = _match_edge_component(es, cands, e -> subpart(src, e, :utility_position),
                                        e -> subpart(dst, e, :utility_position), what, desc)
        for (e, e2) in zip(es, matched)
            ui_comp[e] = e2
        end
    end

    # 9. DecisionPrecedence
    nP = nparts(src, :DecisionPrecedence)
    p_comp = Vector{Int}(undef, nP)
    for p in 1:nP
        ed = subpart(src, p, :earlier)
        ld = subpart(src, p, :later)
        ted, tld = d_comp[ed], d_comp[ld]
        cands = Int[p2
                    for p2 in parts(dst, :DecisionPrecedence)
                    if subpart(dst, p2, :earlier) == ted && subpart(dst, p2, :later) == tld]
        isempty(cands) &&
            throw(ArgumentError("$what: decision precedence :$(decision_name(src, ed)) => :$(decision_name(src, ld)) has no matching precedence :$(decision_name(dst, ted)) => :$(decision_name(dst, tld)) in codomain"))
        p_comp[p] = first(cands)
    end

    f = ACSetTransformation((Variable=v_comp, State=s_comp, Mechanism=m_comp, Input=i_comp,
                             Decision=d_comp, InformationInput=info_comp, Utility=u_comp,
                             UtilityInput=ui_comp, DecisionPrecedence=p_comp),
                            unlabel_influence_diagram(src), unlabel_influence_diagram(dst))
    return InfluenceDiagramMorphism(src, dst, f, vmap_dict, smaps_dict, dmap_dict,
                                    umap_dict)
end

"""
    id_morphism(id::InfluenceDiagram) -> InfluenceDiagramMorphism

The identity [`InfluenceDiagramMorphism`](@ref) `id → id` across all nine sorts of
[`SchInfluenceDiagramStruct`](@ref).
"""
function id_morphism(id::InfluenceDiagram)
    s = unlabel_influence_diagram(id)
    f = ACSetTransformation((Variable=collect(1:nparts(id, :Variable)),
                             State=collect(1:nparts(id, :State)),
                             Mechanism=collect(1:nparts(id, :Mechanism)),
                             Input=collect(1:nparts(id, :Input)),
                             Decision=collect(1:nparts(id, :Decision)),
                             InformationInput=collect(1:nparts(id, :InformationInput)),
                             Utility=collect(1:nparts(id, :Utility)),
                             UtilityInput=collect(1:nparts(id, :UtilityInput)),
                             DecisionPrecedence=collect(1:nparts(id, :DecisionPrecedence))),
                            s, s)
    vmap = Dict{Symbol,Symbol}(variable_name(id, v) => variable_name(id, v)
                               for v in parts(id, :Variable))
    smaps = Dict{Symbol,Dict{Symbol,Symbol}}(variable_name(id, v) => Dict{Symbol,Symbol}(st => st
                                                                                         for st in
                                                                                             states(id,
                                                                                                    v))
                                             for v in parts(id, :Variable))
    dmap = Dict{Symbol,Symbol}(decision_name(id, d) => decision_name(id, d)
                               for d in parts(id, :Decision))
    umap = Dict{Symbol,Symbol}(utility_name(id, u) => utility_name(id, u)
                               for u in parts(id, :Utility))
    return InfluenceDiagramMorphism(id, id, f, vmap, smaps, dmap, umap)
end

"""
    compose_morphisms(f::InfluenceDiagramMorphism, g::InfluenceDiagramMorphism) -> InfluenceDiagramMorphism

Compose two [`InfluenceDiagramMorphism`](@ref)s `f : A → B` and `g : B → C` in
diagrammatic order (`f` then `g`), verifying `f.codom_diagram == g.dom_diagram` and
composing the 9-sort `ACSetTransformation`s together with `variable_map`, `state_maps`,
`decision_map`, and `utility_map`.
"""
function compose_morphisms(f::InfluenceDiagramMorphism, g::InfluenceDiagramMorphism)
    f.codom_diagram == g.dom_diagram ||
        throw(ArgumentError("compose_morphisms: codomain of first morphism does not equal domain of second morphism"))
    cat = infer_acset_cat(dom(f.structural_map))
    comp_map = force(compose[cat](f.structural_map, g.structural_map))
    vmap = Dict{Symbol,Symbol}(k => g.variable_map[v] for (k, v) in f.variable_map)
    smaps = Dict{Symbol,Dict{Symbol,Symbol}}(vname => Dict{Symbol,Symbol}(st => g.state_maps[f.variable_map[vname]][t]
                                                                          for (st, t) in sm)
                                             for (vname, sm) in f.state_maps)
    dmap = Dict{Symbol,Symbol}(k => g.decision_map[v] for (k, v) in f.decision_map)
    umap = Dict{Symbol,Symbol}(k => g.utility_map[v] for (k, v) in f.utility_map)
    return InfluenceDiagramMorphism(f.dom_diagram, g.codom_diagram, comp_map, vmap, smaps,
                                    dmap, umap)
end

compose(f::InfluenceDiagramMorphism, g::InfluenceDiagramMorphism) = compose_morphisms(f, g)
function compose(f::InfluenceDiagramMorphism, g::InfluenceDiagramMorphism,
                 hs::InfluenceDiagramMorphism...)
    return foldl(compose_morphisms, hs; init=compose_morphisms(f, g))
end
⋅(f::InfluenceDiagramMorphism, g::InfluenceDiagramMorphism) = compose_morphisms(f, g)

"""
    is_valid_morphism(m::InfluenceDiagramMorphism) -> Bool

Whether `m.structural_map` is a natural 9-sort transformation from
`unlabel_influence_diagram(m.dom_diagram)` to `unlabel_influence_diagram(m.codom_diagram)`
agreeing with `m.variable_map`, `m.state_maps`, `m.decision_map`, and `m.utility_map`.
"""
function is_valid_morphism(m::InfluenceDiagramMorphism)
    return _id_morphism_validation_error(m.dom_diagram, m.codom_diagram, m.structural_map,
                                         m.variable_map, m.state_maps, m.decision_map,
                                         m.utility_map) === nothing
end

"""
    is_state_coarsening(m::InfluenceDiagramMorphism) -> Bool

Whether `m` is a valid state coarsening: bijective on `Variable`, surjective on `State`,
and strictly non-injective on at least one variable's states.
"""
function is_state_coarsening(m::InfluenceDiagramMorphism)
    is_valid_morphism(m) || return false
    return _is_state_coarsening_parts(m.dom_diagram, m.codom_diagram, m.structural_map)
end

# Kernel and utility pushforward
################################

function pushforward_kernels(m::InfluenceDiagramMorphism, kernels::AbstractDict;
                             weights=nothing, atol::Real=DEFAULT_ATOL)
    is_valid_morphism(m) ||
        throw(ArgumentError("pushforward_kernels: morphism is not valid"))
    return _pushforward_bn_kernels(m.dom_diagram, m.codom_diagram, m.structural_map,
                                   kernels; weights=weights, atol=atol)
end

function pushforward_kernels(m::InfluenceDiagramMorphism, model::InfluenceDiagramModel;
                             weights=nothing, atol::Real=DEFAULT_ATOL)
    is_valid_morphism(m) ||
        throw(ArgumentError("pushforward_kernels: morphism is not valid"))
    return _pushforward_bn_kernels(syntax(model), m.codom_diagram, m.structural_map,
                                   _extract_model_kernels(bayes_model(model));
                                   weights=weights, atol=atol)
end

function _utility_slot_bijection(src_id::InfluenceDiagram, u_src::Int,
                                 dst_id::InfluenceDiagram, u_dst::Int,
                                 ui_comp::Vector{Int})
    src_eids = utility_input_ids(src_id, u_src)
    dst_eids = utility_input_ids(dst_id, u_dst)
    length(src_eids) == length(dst_eids) ||
        throw(ArgumentError("pushforward_utilities: utility :$(utility_name(src_id, u_src)) has $(length(src_eids)) scope variables but codomain utility :$(utility_name(dst_id, u_dst)) has $(length(dst_eids))"))
    mapped = Int[ui_comp[e] for e in src_eids]
    allunique(mapped) ||
        throw(ArgumentError("pushforward_utilities: morphism merges distinct scope variables of utility :$(utility_name(src_id, u_src))"))
    src_by_dst = Dict{Int,Int}(mapped[i] => i for i in eachindex(src_eids))
    perm = Vector{Int}(undef, length(dst_eids))
    for (j, e2) in enumerate(dst_eids)
        haskey(src_by_dst, e2) ||
            throw(ArgumentError("pushforward_utilities: codomain utility input $e2 of :$(utility_name(dst_id, u_dst)) has no preimage in :$(utility_name(src_id, u_src))"))
        perm[j] = src_by_dst[e2]
    end
    return perm
end

"""
    pushforward_utilities(m::InfluenceDiagramMorphism, utilities::AbstractDict;
                          weights = nothing) -> Dict{Symbol,TabularUtility}
    pushforward_utilities(m::InfluenceDiagramMorphism, model::InfluenceDiagramModel;
                          weights = nothing) -> Dict{Symbol,TabularUtility}

Coarsen or relabel `TabularUtility` (or `FunctionUtility`) tables along an
[`InfluenceDiagramMorphism`](@ref) `m : src → dst`, returning a `Dict{Symbol,TabularUtility}`
keyed by codomain utility name.

For each utility node `u` mapped to `u'` with bijectively matched scope variables
`X_1, …, X_k ↦ Y_1, …, Y_k`, the value at each coarse scope assignment `(c_1, …, c_k)` is
the weighted average of `U_u` over the fiber `π_{X_1}⁻¹(c_1) × … × π_{X_k}⁻¹(c_k)` using
`weights` (uniform within each fiber by default, or per-variable state weights as in
`pushforward_kernels`). Exact `Rational` utility tables are preserved whenever the fiber
weights are exact. When utilities are constant on fibers, `pushforward_utilities` is
independent of `weights` and strictly functorial:
`pushforward_utilities(compose_morphisms(f, g), U) ≈ pushforward_utilities(g, pushforward_utilities(f, U))`.
"""
function pushforward_utilities(m::InfluenceDiagramMorphism, utilities::AbstractDict;
                               weights=nothing)
    is_valid_morphism(m) ||
        throw(ArgumentError("pushforward_utilities: morphism is not valid"))
    src_id, dst_id = m.dom_diagram, m.codom_diagram
    s_comp = _comp_vec(m.structural_map, :State)
    u_comp = _comp_vec(m.structural_map, :Utility)
    ui_comp = _comp_vec(m.structural_map, :UtilityInput)

    seen_dst_u = Set{Int}()
    out = Dict{Symbol,TabularUtility}()

    for u_src in InfluenceDiagrams.utilities(src_id)
        u_dst = u_comp[u_src]
        u_dst in seen_dst_u &&
            throw(ArgumentError("pushforward_utilities: multiple source utilities map to codomain utility :$(utility_name(dst_id, u_dst))"))
        push!(seen_dst_u, u_dst)

        uname_src = utility_name(src_id, u_src)
        uname_dst = utility_name(dst_id, u_dst)
        util_src = _lookup_utility(src_id, u_src, utilities)
        if util_src === nothing
            ref = subpart(src_id, u_src, :utility_ref)
            throw(MissingUtilityError(uname_src, ref isa KernelRef ? ref : NoRef()))
        end

        src_sc = utility_scope(src_id, u_src)
        dst_sc = utility_scope(dst_id, u_dst)
        src_for_dst = _utility_slot_bijection(src_id, u_src, dst_id, u_dst, ui_comp)
        dst_for_src = invperm(src_for_dst)

        src_axes = FiniteAxis[axis(src_id, v) for v in src_sc]
        dst_axes = FiniteAxis[axis(dst_id, w) for w in dst_sc]
        src_table = utility_table(util_src, src_axes)

        k = length(dst_sc)
        if k == 0
            out[uname_dst] = TabularUtility(dst_axes, copy(src_table))
            continue
        end

        fibers_list = Vector{Vector{Vector{Int}}}(undef, k)
        ws_list = Vector{Vector{Vector}}(undef, k)
        all_rational_w = true
        for j in 1:k
            fibs, fws = _fiber_weights(src_id, src_sc[src_for_dst[j]], dst_id, dst_sc[j],
                                       s_comp, weights)
            fibers_list[j] = fibs
            ws_list[j] = fws
            all_rational_w &= all(fw -> eltype(fw) <: Rational, fws)
        end

        T_el = (eltype(src_table) <: Rational && all_rational_w) ?
               promote_type(eltype(src_table), Rational{BigInt}) : Float64
        dst_dims = Tuple(length(a) for a in dst_axes)
        table = zeros(T_el, dst_dims)

        for ci_dst in CartesianIndices(dst_dims)
            choice_ranges = ntuple(j -> 1:length(fibers_list[j][ci_dst[j]]), k)
            acc = zero(T_el)
            for ch in CartesianIndices(choice_ranges)
                wt = one(T_el)
                for j in 1:k
                    wt *= convert(T_el, ws_list[j][ci_dst[j]][ch[j]])
                end
                iszero(wt) && continue
                fine_src_idx = ntuple(i -> fibers_list[dst_for_src[i]][ci_dst[dst_for_src[i]]][ch[dst_for_src[i]]],
                                      k)
                acc += wt * convert(T_el, src_table[fine_src_idx...])
            end
            table[ci_dst] = acc
        end

        out[uname_dst] = T_el <: Rational ? TabularUtility{T_el}(dst_axes, table) :
                         TabularUtility(dst_axes, table)
    end
    return out
end

function pushforward_utilities(m::InfluenceDiagramMorphism, model::InfluenceDiagramModel;
                               weights=nothing)
    return pushforward_utilities(m, bound_utilities(model); weights=weights)
end
