"""
Categorical stratification of influence diagrams via 9-sort Catlab pullbacks, additive
utility lifting, and stochastic kernel lifting.

A structural influence diagram `M` and a stratum topology `S` are typed over a shared base
diagram `B` via natural transformations `f_M : U(M) -> U(B)` and `f_S : U(S) -> U(B)` in
the unlabelled 9-sort structural category of [`InfluenceDiagramStruct`](@ref). The
stratified diagram is the genuine Catlab pullback `U(M) ×_{U(B)} U(S)` across all nine
objects (`Variable`, `State`, `Mechanism`, `Input`, `Decision`, `InformationInput`,
`Utility`, `UtilityInput`, `DecisionPrecedence`), re-labelled deterministically with lifted
interfaces, preserved observability flags, immutable `:stratify` provenance events, and
additive utility lifting `U_strat(x) = Σ_k w_k U_k(x_k)`.
"""

# Unlabelled 9-sort structural schema
#####################################

"""
    SchInfluenceDiagramStruct

Unlabelled structural schema of an influence diagram: the exact nine objects (`Variable`,
`State`, `Mechanism`, `Input`, `Decision`, `InformationInput`, `Utility`, `UtilityInput`,
`DecisionPrecedence`) and eleven homs of `SchInfluenceDiagram`, with all attributes
forgotten so that Catlab pullbacks operate purely structurally.
"""
const SchInfluenceDiagramStruct = BasicSchema([:Variable, :State, :Mechanism, :Input,
                                               :Decision, :InformationInput, :Utility,
                                               :UtilityInput, :DecisionPrecedence],
                                              [(:state_variable, :State, :Variable),
                                               (:target, :Mechanism, :Variable),
                                               (:input_mechanism, :Input, :Mechanism),
                                               (:input_variable, :Input, :Variable),
                                               (:decision_variable, :Decision, :Variable),
                                               (:information_decision, :InformationInput,
                                                :Decision),
                                               (:information_variable, :InformationInput,
                                                :Variable),
                                               (:utility_node, :UtilityInput, :Utility),
                                               (:utility_variable, :UtilityInput,
                                                :Variable),
                                               (:earlier, :DecisionPrecedence, :Decision),
                                               (:later, :DecisionPrecedence, :Decision)])

"""
    InfluenceDiagramStruct

Unlabelled ACSet type for [`SchInfluenceDiagramStruct`](@ref), with all eleven homs
indexed. Returned by [`unlabel_influence_diagram`](@ref) and used as the ambient category
for genuine 9-sort Catlab pullbacks in `stratify`.
"""
@acset_type InfluenceDiagramStruct(SchInfluenceDiagramStruct;
                                   index=[:state_variable, :target, :input_mechanism,
                                          :input_variable, :decision_variable,
                                          :information_decision, :information_variable,
                                          :utility_node, :utility_variable, :earlier,
                                          :later])

"""
    unlabel_influence_diagram(id::AbstractInfluenceDiagram) -> InfluenceDiagramStruct
    unlabel_influence_diagram(o::OpenInfluenceDiagram) -> InfluenceDiagramStruct

Forget all attributes (names, positions and references) of `id` (or the apex of `o`),
returning an [`InfluenceDiagramStruct`](@ref) with identical part numbering on all nine
objects.
"""
function unlabel_influence_diagram(id::AbstractInfluenceDiagram)
    s = InfluenceDiagramStruct()
    add_parts!(s, :Variable, nparts(id, :Variable))
    add_parts!(s, :State, nparts(id, :State);
               state_variable=collect(Int, subpart(id, :state_variable)))
    add_parts!(s, :Mechanism, nparts(id, :Mechanism);
               target=collect(Int, subpart(id, :target)))
    add_parts!(s, :Input, nparts(id, :Input);
               input_mechanism=collect(Int, subpart(id, :input_mechanism)),
               input_variable=collect(Int, subpart(id, :input_variable)))
    add_parts!(s, :Decision, nparts(id, :Decision);
               decision_variable=collect(Int, subpart(id, :decision_variable)))
    add_parts!(s, :InformationInput, nparts(id, :InformationInput);
               information_decision=collect(Int, subpart(id, :information_decision)),
               information_variable=collect(Int, subpart(id, :information_variable)))
    add_parts!(s, :Utility, nparts(id, :Utility))
    add_parts!(s, :UtilityInput, nparts(id, :UtilityInput);
               utility_node=collect(Int, subpart(id, :utility_node)),
               utility_variable=collect(Int, subpart(id, :utility_variable)))
    add_parts!(s, :DecisionPrecedence, nparts(id, :DecisionPrecedence);
               earlier=collect(Int, subpart(id, :earlier)),
               later=collect(Int, subpart(id, :later)))
    return s
end

unlabel_influence_diagram(o::OpenInfluenceDiagram) = unlabel_influence_diagram(apex(o))

_base_id(id::AbstractInfluenceDiagram) = id
_base_id(o::OpenInfluenceDiagram) = apex(o)

# Edge-type registry for InfluenceDiagram type nets (bounded FIFO keyed by objectid; avoids WeakRef on immutable ACSets)
########################################################################################################################

const _IDEdgeMaps = NamedTuple{(:input, :info, :utility_input, :precedence),
                               NTuple{4,Dict{Symbol,Int}}}

const _ID_EDGE_TYPE_REGISTRY = Dict{UInt,_IDEdgeMaps}()
const _ID_EDGE_TYPE_ORDER = UInt[]
const _ID_EDGE_TYPE_LIMIT = 4096

function _register_id_edge_types!(type_net::InfluenceDiagram, maps::_IDEdgeMaps)
    key = objectid(type_net)
    if !haskey(_ID_EDGE_TYPE_REGISTRY, key)
        push!(_ID_EDGE_TYPE_ORDER, key)
        if length(_ID_EDGE_TYPE_ORDER) > _ID_EDGE_TYPE_LIMIT
            delete!(_ID_EDGE_TYPE_REGISTRY, popfirst!(_ID_EDGE_TYPE_ORDER))
        end
    end
    _ID_EDGE_TYPE_REGISTRY[key] = maps
    return type_net
end

function _id_edge_type_maps(type_net::InfluenceDiagram)
    entry = get(_ID_EDGE_TYPE_REGISTRY, objectid(type_net), nothing)
    entry !== nothing && return entry
    return (input=Dict{Symbol,Int}(), info=Dict{Symbol,Int}(),
            utility_input=Dict{Symbol,Int}(), precedence=Dict{Symbol,Int}())
end

# Typed influence diagrams and stratum topologies
#################################################

"""
    TypedInfluenceDiagram(diagram, type_net, type_map)

An influence diagram (`InfluenceDiagram` or [`OpenInfluenceDiagram`](@ref)) typed over a
base diagram `type_net` via a natural `ACSetTransformation`
`type_map : unlabel_influence_diagram(diagram) -> unlabel_influence_diagram(type_net)`.
The inner constructor verifies domain, codomain and naturality across all nine objects of
[`SchInfluenceDiagramStruct`](@ref).

Build instances ergonomically with [`id_type_net`](@ref),
[`typed_influence_diagram`](@ref) and [`stratum_influence_diagram`](@ref).
"""
struct TypedInfluenceDiagram{D<:Union{InfluenceDiagram,OpenInfluenceDiagram},
                             T<:ACSetTransformation}
    diagram::D
    type_net::InfluenceDiagram
    type_map::T
    function TypedInfluenceDiagram(diagram::D, type_net::InfluenceDiagram,
                                   type_map::T) where {D<:Union{InfluenceDiagram,
                                                                OpenInfluenceDiagram},
                                                       T<:ACSetTransformation}
        expected_dom = unlabel_influence_diagram(diagram)
        expected_codom = unlabel_influence_diagram(type_net)
        dom(type_map) == expected_dom ||
            throw(ArgumentError("TypedInfluenceDiagram: dom(type_map) does not match unlabel_influence_diagram(diagram)"))
        codom(type_map) == expected_codom ||
            throw(ArgumentError("TypedInfluenceDiagram: codom(type_map) does not match unlabel_influence_diagram(type_net)"))
        is_natural(type_map) ||
            throw(ArgumentError("TypedInfluenceDiagram: type_map is not a natural transformation across all 9 objects"))
        return new{D,T}(diagram, type_net, type_map)
    end
end

function Base.show(io::IO, td::TypedInfluenceDiagram)
    id = _base_id(td.diagram)
    kind = td.diagram isa OpenInfluenceDiagram ? "open" : "closed"
    return print(io, "TypedInfluenceDiagram(", kind, ", ", nparts(id, :Variable),
                 " variables, ", nparts(id, :Decision), " decisions, ",
                 nparts(id, :Utility), " utilities -> ", nparts(td.type_net, :Variable),
                 " types)")
end

function _normalize_id_pair_specs(entries, what::AbstractString)
    specs = Pair{Symbol,Pair{Symbol,Symbol}}[]
    for entry in entries
        if entry isa Pair{Symbol,<:Pair{Symbol,Symbol}}
            push!(specs, entry.first => (entry.second.first => entry.second.second))
        elseif entry isa Pair{Symbol,Symbol}
            push!(specs, Symbol(entry.first, :_to_, entry.second) => entry)
        else
            throw(ArgumentError("id_type_net: $what entries must be `name => (src => tgt)` or `src => tgt`, got $(repr(entry))"))
        end
    end
    return specs
end

function _normalize_decision_specs(vtypes::Vector{Symbol}, decision_types)
    if decision_types === nothing
        return Pair{Symbol,Symbol}[t => t for t in vtypes]
    end
    specs = Pair{Symbol,Symbol}[]
    for entry in decision_types
        if entry isa Symbol
            push!(specs, entry => entry)
        elseif entry isa Pair{Symbol,Symbol}
            push!(specs, entry)
        else
            throw(ArgumentError("id_type_net: decision_types entries must be `Symbol` or `dec_name => var_type`, got $(repr(entry))"))
        end
    end
    return specs
end

"""
    id_type_net(; variable_types = [:local], edge_types = nothing,
                decision_types = nothing, info_edge_types = nothing,
                utility_types = nothing, utility_edge_types = nothing,
                precedence_types = nothing) -> InfluenceDiagram

Build a 9-sort typed influence-diagram schema (base object of a stratification pullback) as
an `InfluenceDiagram`.

Each variable type in `variable_types` receives one unit state `:_`, one mechanism
targeting it, and by default one decision type and one utility type of the same name.
Parallel edge types on `Input`, `InformationInput`, `UtilityInput` and `DecisionPrecedence`
(such as `:within => (:local => :local)` and `:coupled => (:local => :local)`) are stored
as distinct parts whose names are resolved by [`typed_influence_diagram`](@ref) and
[`stratum_influence_diagram`](@ref). Supports both per-stratum local decisions/utilities
and shared regional decisions/utilities (for example `variable_types = [:local, :regional]`).
"""
function id_type_net(; variable_types::AbstractVector{Symbol}=[:local], edge_types=nothing,
                     decision_types=nothing, info_edge_types=nothing,
                     utility_types=nothing, utility_edge_types=nothing,
                     precedence_types=nothing)
    isempty(variable_types) &&
        throw(ArgumentError("id_type_net: variable_types must be non-empty"))
    vtypes = collect(Symbol, variable_types)
    allunique(vtypes) ||
        throw(ArgumentError("id_type_net: variable_types must be unique, got $vtypes"))

    # Causal Input specs
    edge_specs = if edge_types === nothing
        if length(vtypes) == 1
            t = only(vtypes)
            Pair{Symbol,Pair{Symbol,Symbol}}[:within => (t => t)]
        else
            sp = Pair{Symbol,Pair{Symbol,Symbol}}[]
            for t in vtypes
                push!(sp, Symbol(:within_, t) => (t => t))
            end
            for t1 in vtypes, t2 in vtypes
                t1 == t2 && continue
                push!(sp, Symbol(t1, :_to_, t2) => (t1 => t2))
            end
            sp
        end
    else
        _normalize_id_pair_specs(edge_types, "edge_types")
    end

    dec_specs = _normalize_decision_specs(vtypes, decision_types)
    dec_names = Symbol[first(p) for p in dec_specs]
    allunique(dec_names) ||
        throw(ArgumentError("id_type_net: decision_types names must be unique, got $dec_names"))

    utypes = utility_types === nothing ? copy(vtypes) : collect(Symbol, utility_types)
    allunique(utypes) ||
        throw(ArgumentError("id_type_net: utility_types must be unique, got $utypes"))

    # InformationInput specs
    info_specs = if info_edge_types === nothing
        sp = Pair{Symbol,Pair{Symbol,Symbol}}[]
        seen_names = Set{Symbol}()
        seen_pairs = Set{Tuple{Symbol,Symbol}}()
        # Mirror edge_specs onto every decision controlling the target variable type.
        for (ename, (src, tgt)) in edge_specs
            for (dname, d_vt) in dec_specs
                d_vt == tgt || continue
                nm = ename in seen_names ? Symbol(ename, :_, dname) : ename
                push!(seen_names, nm)
                push!(seen_pairs, (src, dname))
                push!(sp, nm => (src => dname))
            end
        end
        # Ensure every (var_type, dec_name) pair has at least one information edge.
        for vt in vtypes, (dname, _) in dec_specs
            (vt, dname) in seen_pairs && continue
            nm = Symbol(:info_, vt, :_to_, dname)
            while nm in seen_names
                nm = Symbol(nm, :_)
            end
            push!(seen_names, nm)
            push!(seen_pairs, (vt, dname))
            push!(sp, nm => (vt => dname))
        end
        sp
    else
        _normalize_id_pair_specs(info_edge_types, "info_edge_types")
    end

    # UtilityInput specs
    util_edge_specs = if utility_edge_types === nothing
        sp = Pair{Symbol,Pair{Symbol,Symbol}}[]
        for u in utypes, v in vtypes
            nm = if length(utypes) == 1 && length(vtypes) == 1 && v == u
                :within
            elseif v == u
                Symbol(:within_, u)
            else
                Symbol(v, :_to_, u)
            end
            push!(sp, nm => (v => u))
        end
        sp
    else
        _normalize_id_pair_specs(utility_edge_types, "utility_edge_types")
    end

    # DecisionPrecedence specs
    prec_specs = if precedence_types === nothing
        sp = Pair{Symbol,Pair{Symbol,Symbol}}[]
        for d in dec_names
            nm = length(dec_names) == 1 ? :prec_within : Symbol(:prec_within_, d)
            push!(sp, nm => (d => d))
        end
        for d1 in dec_names, d2 in dec_names
            d1 == d2 && continue
            push!(sp, Symbol(:prec_, d1, :_to_, d2) => (d1 => d2))
        end
        sp
    else
        _normalize_id_pair_specs(precedence_types, "precedence_types")
    end

    type_net = InfluenceDiagram()
    mech_for = Dict{Symbol,Int}()
    for vt in vtypes
        v = add_variable!(type_net, vt; states=[:_])
        mech_for[vt] = add_mechanism!(type_net, v; name=Symbol(vt, "_mechanism"))
    end

    input_ids_map = Dict{Symbol,Int}()
    for (ename, (src, tgt)) in edge_specs
        haskey(input_ids_map, ename) &&
            throw(ArgumentError("id_type_net: duplicate edge type name :$ename"))
        has_variable(type_net, src) ||
            throw(ArgumentError("id_type_net: edge :$ename references unknown source type :$src"))
        has_variable(type_net, tgt) ||
            throw(ArgumentError("id_type_net: edge :$ename references unknown target type :$tgt"))
        input_ids_map[ename] = add_input!(type_net, mech_for[tgt],
                                          variable_id(type_net, src))
    end

    dec_for = Dict{Symbol,Int}()
    for (dname, d_vt) in dec_specs
        has_variable(type_net, d_vt) ||
            throw(ArgumentError("id_type_net: decision type :$dname references unknown variable type :$d_vt"))
        dec_for[dname] = add_decision!(type_net, variable_id(type_net, d_vt); name=dname)
    end

    info_ids_map = Dict{Symbol,Int}()
    for (ename, (src, dname)) in info_specs
        haskey(info_ids_map, ename) &&
            throw(ArgumentError("id_type_net: duplicate info edge type name :$ename"))
        has_variable(type_net, src) ||
            throw(ArgumentError("id_type_net: info edge :$ename references unknown variable type :$src"))
        haskey(dec_for, dname) ||
            throw(ArgumentError("id_type_net: info edge :$ename references unknown decision type :$dname"))
        info_ids_map[ename] = add_information!(type_net, dec_for[dname],
                                               variable_id(type_net, src))
    end

    util_for = Dict{Symbol,Int}()
    for ut in utypes
        util_for[ut] = add_utility!(type_net, ut)
    end

    uinput_ids_map = Dict{Symbol,Int}()
    for (ename, (src, ut)) in util_edge_specs
        haskey(uinput_ids_map, ename) &&
            throw(ArgumentError("id_type_net: duplicate utility edge type name :$ename"))
        has_variable(type_net, src) ||
            throw(ArgumentError("id_type_net: utility edge :$ename references unknown variable type :$src"))
        haskey(util_for, ut) ||
            throw(ArgumentError("id_type_net: utility edge :$ename references unknown utility type :$ut"))
        uinput_ids_map[ename] = add_utility_input!(type_net, util_for[ut],
                                                   variable_id(type_net, src))
    end

    prec_ids_map = Dict{Symbol,Int}()
    for (ename, (e_dec, l_dec)) in prec_specs
        haskey(prec_ids_map, ename) &&
            throw(ArgumentError("id_type_net: duplicate precedence type name :$ename"))
        haskey(dec_for, e_dec) ||
            throw(ArgumentError("id_type_net: precedence :$ename references unknown decision type :$e_dec"))
        haskey(dec_for, l_dec) ||
            throw(ArgumentError("id_type_net: precedence :$ename references unknown decision type :$l_dec"))
        prec_ids_map[ename] = add_precedence!(type_net, dec_for[e_dec] => dec_for[l_dec])
    end

    _register_id_edge_types!(type_net,
                             (input=input_ids_map, info=info_ids_map,
                              utility_input=uinput_ids_map, precedence=prec_ids_map))
    return type_net
end

function _pick_id_edge(candidates::Vector{Int}, edge_map::Dict{Symbol,Int},
                       default_edge_type, preferred_names::Tuple{Vararg{Symbol}},
                       src_label::Symbol, tgt_label::Symbol, what::AbstractString)
    isempty(candidates) &&
        throw(ArgumentError("$what: no matching edge from :$src_label to :$tgt_label in type_net"))
    length(candidates) == 1 && return only(candidates)
    if default_edge_type !== nothing
        eid = _resolve_edge_type_id(edge_map, default_edge_type, maximum(candidates), what)
        eid in candidates && return eid
    end
    for pref in preferred_names
        if haskey(edge_map, pref) && edge_map[pref] in candidates
            return edge_map[pref]
        end
    end
    rev = Dict(v => k for (k, v) in edge_map)
    names = [get(rev, c, c) for c in candidates]
    return throw(ArgumentError("$what: ambiguous parallel edges $names from :$src_label to :$tgt_label; specify edge types explicitly"))
end

function _lookup_named_or_id(id_part::Int, name::Symbol, mapping)
    if mapping isa AbstractDict
        haskey(mapping, id_part) && return mapping[id_part]
        haskey(mapping, name) && return mapping[name]
        return nothing
    elseif mapping isa NamedTuple
        return haskey(mapping, name) ? getfield(mapping, name) : nothing
    end
    for (k, v) in mapping
        (k == id_part || k === name) && return v
    end
    return nothing
end

"""
    typed_influence_diagram(id::Union{InfluenceDiagram,OpenInfluenceDiagram},
                            type_net::InfluenceDiagram;
                            variable_types = Dict(), input_types = Dict(),
                            decision_types = Dict(), info_types = Dict(),
                            utility_types = Dict(), utility_input_types = Dict(),
                            precedence_types = Dict(),
                            default_variable_type = nothing,
                            default_edge_type = nothing) -> TypedInfluenceDiagram

Construct a [`TypedInfluenceDiagram`](@ref) typing `id` over `type_net` by building and
validating the exact natural `ACSetTransformation` across all nine objects of
[`SchInfluenceDiagramStruct`](@ref).

Variables default to `default_variable_type`, the unique variable of `type_net`, or `:local`
when present; utilities whose scope variables all share a single type `t` default to the
matching utility type `t` when present (otherwise `:local` or the unique utility of
`type_net`); decisions default to the unique decision type controlling their action
variable's type; all four edge sorts default to the unique matching edge (or within-type
edge among parallel self-edges).
"""
function typed_influence_diagram(diag::Union{InfluenceDiagram,OpenInfluenceDiagram},
                                 type_net::InfluenceDiagram;
                                 variable_types=Dict{Symbol,Symbol}(), input_types=Dict(),
                                 decision_types=Dict{Symbol,Symbol}(), info_types=Dict(),
                                 utility_types=Dict{Symbol,Symbol}(),
                                 utility_input_types=Dict(), precedence_types=Dict(),
                                 default_variable_type::Union{Nothing,Symbol}=nothing,
                                 default_edge_type::Union{Nothing,Symbol,Int}=nothing)
    id = _base_id(diag)
    def_vt = _default_type_var(type_net, default_variable_type)
    if variable_types isa AbstractDict
        for k in keys(variable_types)
            k isa Symbol && !has_variable(id, k) && throw(UnknownVariableError(k))
        end
    end

    # 1. Variable
    vmap = Vector{Int}(undef, nparts(id, :Variable))
    for v in parts(id, :Variable)
        vname = variable_name(id, v)
        assigned = _lookup_named_or_id(v, vname, variable_types)
        if assigned === nothing
            def_vt === nothing &&
                throw(ArgumentError("typed_influence_diagram: variable :$vname has no assigned type and type_net has no unique default type"))
            vmap[v] = def_vt
        else
            vmap[v] = assigned isa Integer ? Int(assigned) : variable_id(type_net, assigned)
        end
    end

    # 2. State
    type_state = Dict{Int,Int}()
    for tv in parts(type_net, :Variable)
        sts = state_ids(type_net, tv)
        length(sts) == 1 ||
            throw(ArgumentError("typed_influence_diagram: type variable :$(variable_name(type_net, tv)) must have 1 unit state"))
        type_state[tv] = only(sts)
    end
    smap = Int[type_state[vmap[subpart(id, s, :state_variable)]] for s in parts(id, :State)]

    # 3. Mechanism
    type_mech = Dict{Int,Int}()
    for tv in parts(type_net, :Variable)
        ms = incident(type_net, tv, :target)
        length(ms) == 1 && (type_mech[tv] = only(ms))
    end
    mmap = Vector{Int}(undef, nparts(id, :Mechanism))
    for m in parts(id, :Mechanism)
        tv = vmap[target(id, m)]
        haskey(type_mech, tv) ||
            throw(ArgumentError("typed_influence_diagram: type variable :$(variable_name(type_net, tv)) has no unique mechanism in type_net"))
        mmap[m] = type_mech[tv]
    end

    edge_maps = _id_edge_type_maps(type_net)

    # 4. Input
    imap = Vector{Int}(undef, nparts(id, :Input))
    for e in parts(id, :Input)
        m = subpart(id, e, :input_mechanism)
        sv = subpart(id, e, :input_variable)
        tv = target(id, m)
        src_t, tgt_m = vmap[sv], mmap[m]
        override = _lookup_edge_override(e, variable_name(id, sv), variable_name(id, tv),
                                         input_types)
        if override !== nothing
            eid = _resolve_edge_type_id(edge_maps.input, override, nparts(type_net, :Input),
                                        "typed_influence_diagram")
            subpart(type_net, eid, :input_variable) == src_t &&
            subpart(type_net, eid, :input_mechanism) == tgt_m ||
                throw(ArgumentError("typed_influence_diagram: causal edge :$(variable_name(id, sv)) => :$(variable_name(id, tv)) is incompatible with assigned edge type $(repr(override))"))
            imap[e] = eid
        else
            candidates = Int[eB
                             for eB in parts(type_net, :Input)
                             if subpart(type_net, eB, :input_variable) == src_t &&
                subpart(type_net, eB, :input_mechanism) == tgt_m]
            tname = variable_name(type_net, vmap[tv])
            imap[e] = _pick_id_edge(candidates, edge_maps.input, default_edge_type,
                                    (:within, Symbol(:within_, tname), :local),
                                    variable_name(type_net, src_t), tname,
                                    "typed_influence_diagram")
        end
    end

    # 5. Decision
    dmap = Vector{Int}(undef, nparts(id, :Decision))
    for d in parts(id, :Decision)
        dname = decision_name(id, d)
        act_t = vmap[decision_variable(id, d)]
        assigned = _lookup_named_or_id(d, dname, decision_types)
        if assigned !== nothing
            did = assigned isa Integer ? Int(assigned) : decision_id(type_net, assigned)
            decision_variable(type_net, did) == act_t ||
                throw(ArgumentError("typed_influence_diagram: decision :$dname controls a variable of type :$(variable_name(type_net, act_t)), incompatible with decision type $(repr(assigned))"))
            dmap[d] = did
        else
            candidates = collect(Int, incident(type_net, act_t, :decision_variable))
            length(candidates) == 1 ||
                throw(ArgumentError("typed_influence_diagram: type variable :$(variable_name(type_net, act_t)) has $(length(candidates)) decision types in type_net; specify decision_types explicitly"))
            dmap[d] = only(candidates)
        end
    end

    # 6. InformationInput
    infomap = Vector{Int}(undef, nparts(id, :InformationInput))
    for e in parts(id, :InformationInput)
        d = subpart(id, e, :information_decision)
        sv = subpart(id, e, :information_variable)
        src_t, tgt_d = vmap[sv], dmap[d]
        override = _lookup_edge_override(e, variable_name(id, sv), decision_name(id, d),
                                         info_types)
        if override !== nothing
            eid = _resolve_edge_type_id(edge_maps.info, override,
                                        nparts(type_net, :InformationInput),
                                        "typed_influence_diagram")
            subpart(type_net, eid, :information_variable) == src_t &&
            subpart(type_net, eid, :information_decision) == tgt_d ||
                throw(ArgumentError("typed_influence_diagram: information edge :$(variable_name(id, sv)) => :$(decision_name(id, d)) is incompatible with assigned info type $(repr(override))"))
            infomap[e] = eid
        else
            candidates = Int[eB
                             for eB in parts(type_net, :InformationInput)
                             if subpart(type_net, eB, :information_variable) == src_t &&
                subpart(type_net, eB, :information_decision) == tgt_d]
            d_tname = decision_name(type_net, tgt_d)
            infomap[e] = _pick_id_edge(candidates, edge_maps.info, default_edge_type,
                                       (:within, Symbol(:within_, d_tname), :info_within,
                                        :local), variable_name(type_net, src_t), d_tname,
                                       "typed_influence_diagram")
        end
    end

    # 7. Utility
    type_util_by_name = Dict{Symbol,Int}(utility_name(type_net, u) => u
                                         for u in parts(type_net, :Utility))
    umap = Vector{Int}(undef, nparts(id, :Utility))
    for u in parts(id, :Utility)
        uname = utility_name(id, u)
        assigned = _lookup_named_or_id(u, uname, utility_types)
        if assigned !== nothing
            umap[u] = assigned isa Integer ? Int(assigned) : utility_id(type_net, assigned)
        elseif nparts(type_net, :Utility) == 1
            umap[u] = 1
        else
            sc_types = unique(Int[vmap[v] for v in utility_scope(id, u)])
            if length(sc_types) == 1 &&
               haskey(type_util_by_name, variable_name(type_net, only(sc_types)))
                umap[u] = type_util_by_name[variable_name(type_net, only(sc_types))]
            elseif haskey(type_util_by_name, :local)
                umap[u] = type_util_by_name[:local]
            elseif def_vt !== nothing &&
                   haskey(type_util_by_name, variable_name(type_net, def_vt))
                umap[u] = type_util_by_name[variable_name(type_net, def_vt)]
            else
                throw(ArgumentError("typed_influence_diagram: utility :$uname has no assigned utility type; specify utility_types explicitly"))
            end
        end
    end

    # 8. UtilityInput
    uimap = Vector{Int}(undef, nparts(id, :UtilityInput))
    for e in parts(id, :UtilityInput)
        u = subpart(id, e, :utility_node)
        sv = subpart(id, e, :utility_variable)
        src_t, tgt_u = vmap[sv], umap[u]
        override = _lookup_edge_override(e, variable_name(id, sv), utility_name(id, u),
                                         utility_input_types)
        if override !== nothing
            eid = _resolve_edge_type_id(edge_maps.utility_input, override,
                                        nparts(type_net, :UtilityInput),
                                        "typed_influence_diagram")
            subpart(type_net, eid, :utility_variable) == src_t &&
            subpart(type_net, eid, :utility_node) == tgt_u ||
                throw(ArgumentError("typed_influence_diagram: utility edge :$(variable_name(id, sv)) => :$(utility_name(id, u)) is incompatible with assigned utility edge type $(repr(override))"))
            uimap[e] = eid
        else
            candidates = Int[eB
                             for eB in parts(type_net, :UtilityInput)
                             if subpart(type_net, eB, :utility_variable) == src_t &&
                subpart(type_net, eB, :utility_node) == tgt_u]
            u_tname = utility_name(type_net, tgt_u)
            uimap[e] = _pick_id_edge(candidates, edge_maps.utility_input, nothing,
                                     (:within, Symbol(:within_, u_tname), :local),
                                     variable_name(type_net, src_t), u_tname,
                                     "typed_influence_diagram")
        end
    end

    # 9. DecisionPrecedence
    pmap = Vector{Int}(undef, nparts(id, :DecisionPrecedence))
    for p in parts(id, :DecisionPrecedence)
        e_d = subpart(id, p, :earlier)
        l_d = subpart(id, p, :later)
        et, lt = dmap[e_d], dmap[l_d]
        override = _lookup_edge_override(p, decision_name(id, e_d), decision_name(id, l_d),
                                         precedence_types)
        if override !== nothing
            pid = _resolve_edge_type_id(edge_maps.precedence, override,
                                        nparts(type_net, :DecisionPrecedence),
                                        "typed_influence_diagram")
            subpart(type_net, pid, :earlier) == et &&
            subpart(type_net, pid, :later) == lt ||
                throw(ArgumentError("typed_influence_diagram: precedence :$(decision_name(id, e_d)) => :$(decision_name(id, l_d)) is incompatible with assigned precedence type $(repr(override))"))
            pmap[p] = pid
        else
            candidates = Int[pB
                             for pB in parts(type_net, :DecisionPrecedence)
                             if subpart(type_net, pB, :earlier) == et &&
                subpart(type_net, pB, :later) == lt]
            e_tname, l_tname = decision_name(type_net, et), decision_name(type_net, lt)
            pmap[p] = _pick_id_edge(candidates, edge_maps.precedence, nothing,
                                    (:prec_within, Symbol(:prec_within_, e_tname), :within),
                                    e_tname, l_tname, "typed_influence_diagram")
        end
    end

    f = ACSetTransformation((Variable=vmap, State=smap, Mechanism=mmap, Input=imap,
                             Decision=dmap, InformationInput=infomap, Utility=umap,
                             UtilityInput=uimap, DecisionPrecedence=pmap),
                            unlabel_influence_diagram(id),
                            unlabel_influence_diagram(type_net))
    return TypedInfluenceDiagram(diag, type_net, f)
end

"""
    stratum_influence_diagram(strata::AbstractVector{Symbol}, type_net::InfluenceDiagram;
                              coupling = Dict(), info_coupling = Dict(),
                              utility_coupling = Dict(), decision_order = :sequential,
                              no_forgetting = false, shared_nodes = Pair{Symbol,Symbol}[],
                              local_type = :local, self_coupling = true) -> TypedInfluenceDiagram

Build a 9-sort stratum topology as a [`TypedInfluenceDiagram`](@ref) over `type_net`.

Each stratum `k in strata` becomes a node typed as `local_type` with one unit state `:_`,
one mechanism, one decision (for each decision type on `local_type`), and one utility
node named `k`; each `node => var_type` in `shared_nodes` adds an unstratified node typed
as `var_type`.

- `coupling` maps causal edge-type names (or `Input` part ids) to cross-stratum pairs
  `u => v` (keeping within-stratum self-edges when `self_coupling = true`).
- `info_coupling` maps information edge-type names (or `InformationInput` part ids) to
  cross-stratum information pairs `u => v`.
- `decision_order`: `:sequential` adds linear `DecisionPrecedence` across `strata`
  (`k_1 => k_2 => ... => k_r`), and with `no_forgetting = true` also adds forward
  cross-stratum `InformationInput` edges `k_i => k_j` (`i < j`); `:none` keeps only
  within-stratum (and cross-type) precedence rows.
"""
function stratum_influence_diagram(strata::AbstractVector{Symbol},
                                   type_net::InfluenceDiagram;
                                   coupling::AbstractDict=Dict{Symbol,
                                                               Vector{Pair{Symbol,Symbol}}}(),
                                   info_coupling::AbstractDict=Dict{Symbol,
                                                                    Vector{Pair{Symbol,
                                                                                Symbol}}}(),
                                   utility_coupling::AbstractDict=Dict{Symbol,
                                                                       Vector{Pair{Symbol,
                                                                                   Symbol}}}(),
                                   decision_order::Symbol=:sequential,
                                   no_forgetting::Bool=false,
                                   shared_nodes::AbstractVector{<:Pair{Symbol,Symbol}}=Pair{Symbol,
                                                                                            Symbol}[],
                                   local_type::Symbol=:local, self_coupling::Bool=true)
    decision_order in (:sequential, :none) ||
        throw(ArgumentError("stratum_influence_diagram: decision_order must be :sequential or :none, got :$decision_order"))
    allunique(strata) ||
        throw(ArgumentError("stratum_influence_diagram: strata names must be unique, got $(collect(strata))"))
    has_variable(type_net, local_type) ||
        throw(ArgumentError("stratum_influence_diagram: local_type :$local_type is not a variable of type_net"))
    local_tid = variable_id(type_net, local_type)

    node_specs = Pair{Symbol,Int}[k => local_tid for k in strata]
    seen_names = Set{Symbol}(strata)
    for (nname, vt) in shared_nodes
        nname in seen_names &&
            throw(ArgumentError("stratum_influence_diagram: duplicate node name :$nname"))
        has_variable(type_net, vt) ||
            throw(ArgumentError("stratum_influence_diagram: shared node :$nname references unknown type :$vt"))
        push!(seen_names, nname)
        push!(node_specs, nname => variable_id(type_net, vt))
    end
    isempty(node_specs) &&
        throw(ArgumentError("stratum_influence_diagram: at least one stratum or shared node is required"))

    type_state = Dict{Int,Int}()
    type_mech = Dict{Int,Int}()
    for tv in parts(type_net, :Variable)
        sts = state_ids(type_net, tv)
        length(sts) == 1 ||
            throw(ArgumentError("stratum_influence_diagram: type variable :$(variable_name(type_net, tv)) must have 1 unit state"))
        type_state[tv] = only(sts)
        ms = incident(type_net, tv, :target)
        length(ms) == 1 ||
            throw(ArgumentError("stratum_influence_diagram: type variable :$(variable_name(type_net, tv)) must have 1 mechanism"))
        type_mech[tv] = only(ms)
    end

    edge_maps = _id_edge_type_maps(type_net)
    coupling_by_eid = Dict{Int,Vector{Pair{Symbol,Symbol}}}()
    for (k, ps) in coupling
        eid = _resolve_edge_type_id(edge_maps.input, k, nparts(type_net, :Input),
                                    "stratum_influence_diagram")
        coupling_by_eid[eid] = collect(Pair{Symbol,Symbol}, ps)
    end
    info_by_eid = Dict{Int,Vector{Pair{Symbol,Symbol}}}()
    for (k, ps) in info_coupling
        eid = _resolve_edge_type_id(edge_maps.info, k, nparts(type_net, :InformationInput),
                                    "stratum_influence_diagram")
        info_by_eid[eid] = collect(Pair{Symbol,Symbol}, ps)
    end
    util_by_eid = Dict{Int,Vector{Pair{Symbol,Symbol}}}()
    for (k, ps) in utility_coupling
        eid = _resolve_edge_type_id(edge_maps.utility_input, k,
                                    nparts(type_net, :UtilityInput),
                                    "stratum_influence_diagram")
        util_by_eid[eid] = collect(Pair{Symbol,Symbol}, ps)
    end

    S = InfluenceDiagram()
    vmap = Int[]
    smap = Int[]
    mmap = Int[]
    imap = Int[]
    dmap = Int[]
    infomap = Int[]
    umap = Int[]
    uimap = Int[]
    pmap = Int[]

    nodes_by_type = Dict{Int,Vector{Int}}()
    node_id = Dict{Symbol,Int}()
    node_type = Dict{Int,Int}()
    node_mech = Dict{Int,Int}()
    decs_by_type = Dict{Int,Vector{Int}}()
    node_dec = Dict{Tuple{Int,Int},Int}()   # (node_var_id, type_dec_id) => strat_dec_id
    utils_by_type = Dict{Int,Vector{Int}}()
    node_util = Dict{Tuple{Int,Int},Int}()  # (node_var_id, type_util_id) => strat_util_id

    type_util_by_name = Dict{Symbol,Int}(utility_name(type_net, u) => u
                                         for u in parts(type_net, :Utility))
    single_util_fallback = nparts(type_net, :Utility) == 1 &&
                           !haskey(type_util_by_name, local_type)

    for (nname, tid) in node_specs
        v = add_variable!(S, nname; states=[:_])
        m = add_mechanism!(S, v; name=Symbol(nname, "_mechanism"))
        push!(vmap, tid)
        push!(smap, type_state[tid])
        push!(mmap, type_mech[tid])
        push!(get!(nodes_by_type, tid, Int[]), v)
        node_id[nname] = v
        node_type[v] = tid
        node_mech[v] = m

        t_decs = collect(Int, incident(type_net, tid, :decision_variable))
        for dB in t_decs
            dname = length(t_decs) == 1 ? nname :
                    Symbol(nname, "_", decision_name(type_net, dB))
            d = add_decision!(S, v; name=dname)
            push!(dmap, dB)
            push!(get!(decs_by_type, dB, Int[]), d)
            node_dec[(v, dB)] = d
        end

        vt_name = variable_name(type_net, tid)
        if haskey(type_util_by_name, vt_name)
            uB = type_util_by_name[vt_name]
            u = add_utility!(S, nname)
            push!(umap, uB)
            push!(get!(utils_by_type, uB, Int[]), u)
            node_util[(v, uB)] = u
        elseif single_util_fallback && tid == local_tid
            uB = 1
            u = add_utility!(S, nname)
            push!(umap, uB)
            push!(get!(utils_by_type, uB, Int[]), u)
            node_util[(v, uB)] = u
        end
    end

    # Causal Input edges
    for eB in parts(type_net, :Input)
        src_t = subpart(type_net, eB, :input_variable)
        tgt_t = target(type_net, subpart(type_net, eB, :input_mechanism))
        edge_pairs = Tuple{Int,Int}[]
        seen = Set{Tuple{Int,Int}}()
        push_e! = (u, v) -> begin
            if !((u, v) in seen)
                push!(seen, (u, v))
                push!(edge_pairs, (u, v))
            end
        end
        if haskey(coupling_by_eid, eB)
            if src_t == tgt_t && self_coupling
                for u in get(nodes_by_type, src_t, Int[])
                    push_e!(u, u)
                end
            end
            for (uname, vname) in coupling_by_eid[eB]
                haskey(node_id, uname) ||
                    throw(ArgumentError("stratum_influence_diagram: coupling references unknown node :$uname"))
                haskey(node_id, vname) ||
                    throw(ArgumentError("stratum_influence_diagram: coupling references unknown node :$vname"))
                u, v = node_id[uname], node_id[vname]
                node_type[u] == src_t && node_type[v] == tgt_t ||
                    throw(ArgumentError("stratum_influence_diagram: coupling :$uname => :$vname does not match edge types :$(variable_name(type_net, src_t)) => :$(variable_name(type_net, tgt_t))"))
                push_e!(u, v)
            end
        elseif src_t == tgt_t
            for u in get(nodes_by_type, src_t, Int[])
                push_e!(u, u)
            end
        else
            for u in get(nodes_by_type, src_t, Int[]), v in
                                                       get(nodes_by_type, tgt_t, Int[])

                push_e!(u, v)
            end
        end
        for (u, v) in edge_pairs
            add_input!(S, node_mech[v], u)
            push!(imap, eB)
        end
    end

    # InformationInput edges
    local_node_ids = Int[node_id[k] for k in strata]
    for eB in parts(type_net, :InformationInput)
        src_t = subpart(type_net, eB, :information_variable)
        tgt_dB = subpart(type_net, eB, :information_decision)
        tgt_t = decision_variable(type_net, tgt_dB)
        edge_pairs = Tuple{Int,Int}[]  # (src_var_id, tgt_dec_id)
        seen = Set{Tuple{Int,Int}}()
        push_e! = (u, d) -> begin
            if !((u, d) in seen)
                push!(seen, (u, d))
                push!(edge_pairs, (u, d))
            end
        end
        if haskey(info_by_eid, eB)
            if src_t == tgt_t && self_coupling
                for u in get(nodes_by_type, src_t, Int[])
                    haskey(node_dec, (u, tgt_dB)) && push_e!(u, node_dec[(u, tgt_dB)])
                end
            end
            for (uname, vname) in info_by_eid[eB]
                haskey(node_id, uname) ||
                    throw(ArgumentError("stratum_influence_diagram: info_coupling references unknown node :$uname"))
                haskey(node_id, vname) ||
                    throw(ArgumentError("stratum_influence_diagram: info_coupling references unknown node :$vname"))
                u, v = node_id[uname], node_id[vname]
                node_type[u] == src_t && haskey(node_dec, (v, tgt_dB)) ||
                    throw(ArgumentError("stratum_influence_diagram: info_coupling :$uname => :$vname does not match info edge types"))
                push_e!(u, node_dec[(v, tgt_dB)])
            end
        elseif src_t == tgt_t
            for u in get(nodes_by_type, src_t, Int[])
                haskey(node_dec, (u, tgt_dB)) && push_e!(u, node_dec[(u, tgt_dB)])
            end
            if no_forgetting && decision_order === :sequential && src_t == local_tid
                for i in 1:(length(local_node_ids) - 1),
                    j in (i + 1):length(local_node_ids)
                    u, v = local_node_ids[i], local_node_ids[j]
                    haskey(node_dec, (v, tgt_dB)) && push_e!(u, node_dec[(v, tgt_dB)])
                end
            end
        else
            for u in get(nodes_by_type, src_t, Int[]), d in
                                                       get(decs_by_type, tgt_dB, Int[])

                push_e!(u, d)
            end
        end
        for (u, d) in edge_pairs
            add_information!(S, d, u)
            push!(infomap, eB)
        end
    end

    # UtilityInput edges
    for eB in parts(type_net, :UtilityInput)
        src_t = subpart(type_net, eB, :utility_variable)
        tgt_uB = subpart(type_net, eB, :utility_node)
        edge_pairs = Tuple{Int,Int}[]  # (src_var_id, tgt_util_id)
        seen = Set{Tuple{Int,Int}}()
        push_e! = (v, u) -> begin
            if !((v, u) in seen)
                push!(seen, (v, u))
                push!(edge_pairs, (v, u))
            end
        end
        same_owner = any(haskey(node_util, (v, tgt_uB))
                         for v in get(nodes_by_type, src_t, Int[]))
        if haskey(util_by_eid, eB)
            if same_owner && self_coupling
                for v in get(nodes_by_type, src_t, Int[])
                    haskey(node_util, (v, tgt_uB)) && push_e!(v, node_util[(v, tgt_uB)])
                end
            end
            for (vname, uname) in util_by_eid[eB]
                haskey(node_id, vname) ||
                    throw(ArgumentError("stratum_influence_diagram: utility_coupling references unknown node :$vname"))
                haskey(node_id, uname) ||
                    throw(ArgumentError("stratum_influence_diagram: utility_coupling references unknown node :$uname"))
                v, u_node = node_id[vname], node_id[uname]
                node_type[v] == src_t && haskey(node_util, (u_node, tgt_uB)) ||
                    throw(ArgumentError("stratum_influence_diagram: utility_coupling :$vname => :$uname does not match utility edge types"))
                push_e!(v, node_util[(u_node, tgt_uB)])
            end
        elseif same_owner
            for v in get(nodes_by_type, src_t, Int[])
                haskey(node_util, (v, tgt_uB)) && push_e!(v, node_util[(v, tgt_uB)])
            end
        else
            for v in get(nodes_by_type, src_t, Int[]),
                u in get(utils_by_type, tgt_uB, Int[])
                push_e!(v, u)
            end
        end
        for (v, u) in edge_pairs
            add_utility_input!(S, u, v)
            push!(uimap, eB)
        end
    end

    # DecisionPrecedence rows
    for pB in parts(type_net, :DecisionPrecedence)
        e_dB = subpart(type_net, pB, :earlier)
        l_dB = subpart(type_net, pB, :later)
        edge_pairs = Tuple{Int,Int}[]
        seen = Set{Tuple{Int,Int}}()
        push_p! = (d1, d2) -> begin
            if !((d1, d2) in seen)
                push!(seen, (d1, d2))
                push!(edge_pairs, (d1, d2))
            end
        end
        if e_dB == l_dB
            for d in get(decs_by_type, e_dB, Int[])
                push_p!(d, d)
            end
            if decision_order === :sequential &&
               decision_variable(type_net, e_dB) == local_tid
                # When a dedicated :prec_sequential edge exists, put cross-stratum order
                # only on it; otherwise place the linear chain on this self-precedence edge.
                seq_id = get(edge_maps.precedence, :prec_sequential, nothing)
                if seq_id === nothing || seq_id == pB
                    for i in 1:(length(local_node_ids) - 1)
                        u1, u2 = local_node_ids[i], local_node_ids[i + 1]
                        if haskey(node_dec, (u1, e_dB)) && haskey(node_dec, (u2, e_dB))
                            push_p!(node_dec[(u1, e_dB)], node_dec[(u2, e_dB)])
                        end
                    end
                end
            end
        else
            for d1 in get(decs_by_type, e_dB, Int[]), d2 in get(decs_by_type, l_dB, Int[])
                push_p!(d1, d2)
            end
        end
        for (d1, d2) in edge_pairs
            add_precedence!(S, d1 => d2)
            push!(pmap, pB)
        end
    end

    f = ACSetTransformation((Variable=vmap, State=smap, Mechanism=mmap, Input=imap,
                             Decision=dmap, InformationInput=infomap, Utility=umap,
                             UtilityInput=uimap, DecisionPrecedence=pmap),
                            unlabel_influence_diagram(S),
                            unlabel_influence_diagram(type_net))
    return TypedInfluenceDiagram(S, type_net, f)
end

# StratifiedInfluenceDiagram and stratify
#########################################

"""
    StratifiedInfluenceDiagram

Result of `stratify` on an `InfluenceDiagram` or [`OpenInfluenceDiagram`](@ref):

- `diagram`: the stratified `InfluenceDiagram` or [`OpenInfluenceDiagram`](@ref) (with
  lifted interfaces, preserved observability flags and an immutable `:stratify`
  [`IDEvent`](@ref) appended to `history(diagram)` for open diagrams);
- `pullback_cone`: the Catlab limit cone returned by `pullback` on
  [`InfluenceDiagramStruct`](@ref);
- `proj1`, `proj2`: the two natural 9-sort pullback projection `ACSetTransformation`s into
  `unlabel_influence_diagram(model)` and `unlabel_influence_diagram(strata)`;
- `type_net`: the common base type `InfluenceDiagram`;
- `variable_map`: `(base_var, stratum_node) => strat_var_name`;
- `mechanism_map`: `(base_mech, stratum_node) => strat_mech_name`;
- `decision_map`: `(base_decision, stratum_node) => strat_decision_name`;
- `utility_map`: `(base_utility, stratum_node) => strat_utility_name`;
- `sep`: separator string used when forming stratified names.
"""
struct StratifiedInfluenceDiagram{D<:Union{InfluenceDiagram,OpenInfluenceDiagram},L,
                                  P1<:ACSetTransformation,P2<:ACSetTransformation}
    diagram::D
    pullback_cone::L
    proj1::P1
    proj2::P2
    type_net::InfluenceDiagram
    variable_map::Dict{Tuple{Symbol,Symbol},Symbol}
    mechanism_map::Dict{Tuple{Symbol,Symbol},Symbol}
    decision_map::Dict{Tuple{Symbol,Symbol},Symbol}
    utility_map::Dict{Tuple{Symbol,Symbol},Symbol}
    sep::String
end

function Base.show(io::IO, s::StratifiedInfluenceDiagram)
    id = _base_id(s.diagram)
    kind = s.diagram isa OpenInfluenceDiagram ? "OpenInfluenceDiagram" : "InfluenceDiagram"
    return print(io, "StratifiedInfluenceDiagram(", kind, ": ", nparts(id, :Variable),
                 " variables, ", nparts(id, :Mechanism), " mechanisms, ",
                 nparts(id, :Decision), " decisions, ", nparts(id, :Utility), " utilities)")
end

"""
    stratify(model::TypedInfluenceDiagram, strata::TypedInfluenceDiagram;
             sep = "_", validate = true, collapse_shared = true) -> StratifiedInfluenceDiagram
    stratify(id::Union{InfluenceDiagram,OpenInfluenceDiagram},
             strata::TypedInfluenceDiagram, type_map;
             sep = "_", validate = true, collapse_shared = true) -> StratifiedInfluenceDiagram
    stratify(id::Union{InfluenceDiagram,OpenInfluenceDiagram},
             strata::AbstractVector{Symbol};
             coupled_edges = Pair{Symbol,Symbol}[], coupling = Pair{Symbol,Symbol}[],
             info_coupled_edges = Pair{Symbol,Symbol}[], info_coupling = Pair{Symbol,Symbol}[],
             shared_variables = Symbol[], shared_utilities = Symbol[],
             decision_order = :sequential, sep = "_", validate = true,
             collapse_shared = true, self_coupling = true) -> StratifiedInfluenceDiagram
    stratify(model::InfluenceDiagramModel, strata_or_typed, args...;
             template = :independent, per_stratum = Dict(),
             utility_per_stratum = Dict(), weights = nothing,
             kernel_weights = nothing, utility_weights = nothing,
             pool_fn = nothing, coupling_fn = nothing, coupling_strength = 0.5,
             no_forgetting = false, note = "", atol = DEFAULT_ATOL,
             kwargs...) -> InfluenceDiagramModel

Stratify an `InfluenceDiagram`, [`OpenInfluenceDiagram`](@ref), or `InfluenceDiagramModel`
via a genuine 9-sort Catlab pullback in [`InfluenceDiagramStruct`](@ref).

For an [`OpenInfluenceDiagram`](@ref), input and output interfaces are pulled back in
deterministic stratum-major then interface order with every `:observed` / `:hidden` flag
preserved, and an immutable `IDEvent(:stratify, ...)` carrying the pullback witness
(`base_summary`, `strata_summary`, `pullback_summary`, `commutes`) is appended to
`history(result.diagram)` without altering mathematical `==`.

On an `InfluenceDiagramModel`, the diagram, chance kernels (via `lift_kernels`) and
additive utilities (via [`lift_utilities`](@ref)) are lifted in one call, returning a valid
`InfluenceDiagramModel` ready for `optimize` and `interpret`. Pass `no_forgetting = true`
to apply `with_no_forgetting` to the stratified model so that
`DecisionVariableElimination` can solve multi-stratum decisions directly.
"""
function stratify(model::TypedInfluenceDiagram, strata::TypedInfluenceDiagram;
                  sep::AbstractString="_", validate::Bool=true, collapse_shared::Bool=true)
    codom(model.type_map) == codom(strata.type_map) ||
        throw(ArgumentError("stratify: model and strata must share the same structural type_net"))
    cat = infer_acset_cat(codom(model.type_map))
    pb = pullback[cat](model.type_map, strata.type_map)
    proj1, proj2 = legs(pb)
    P = apex(pb)

    base_id = _base_id(model.diagram)
    strata_id = _base_id(strata.diagram)
    type_net = model.type_net
    sep_str = String(sep)

    p1_V = _comp_vec(proj1, :Variable)
    p2_V = _comp_vec(proj2, :Variable)
    p1_S = _comp_vec(proj1, :State)
    p1_M = _comp_vec(proj1, :Mechanism)
    p2_M = _comp_vec(proj2, :Mechanism)
    p1_I = _comp_vec(proj1, :Input)
    p2_I = _comp_vec(proj2, :Input)
    p1_D = _comp_vec(proj1, :Decision)
    p2_D = _comp_vec(proj2, :Decision)
    p1_Info = _comp_vec(proj1, :InformationInput)
    p2_Info = _comp_vec(proj2, :InformationInput)
    p1_U = _comp_vec(proj1, :Utility)
    p2_U = _comp_vec(proj2, :Utility)
    p1_UI = _comp_vec(proj1, :UtilityInput)
    p2_UI = _comp_vec(proj2, :UtilityInput)

    strata_vtypes = _comp_vec(strata.type_map, :Variable)
    singleton_vtypes = collapse_shared ?
                       _singleton_types(strata_vtypes, nparts(type_net, :Variable),
                                        variable_names(type_net)) : Set{Int}()
    strata_utypes = _comp_vec(strata.type_map, :Utility)
    singleton_utypes = collapse_shared ?
                       _singleton_types(strata_utypes, nparts(type_net, :Utility),
                                        utility_names(type_net)) : Set{Int}()

    # 1. Variables
    nV = nparts(P, :Variable)
    var_collapsed = Vector{Bool}(undef, nV)
    var_names = Vector{Symbol}(undef, nV)
    for v in 1:nV
        sv = p2_V[v]
        var_collapsed[v] = strata_vtypes[sv] in singleton_vtypes
        var_names[v] = _strat_var_name(variable_name(base_id, p1_V[v]),
                                       variable_name(strata_id, sv), sep_str,
                                       var_collapsed[v])
    end
    if collapse_shared && allunique(variable_names(base_id)) && !allunique(var_names)
        counts = Dict{Symbol,Int}()
        for nm in var_names
            counts[nm] = get(counts, nm, 0) + 1
        end
        for v in 1:nV
            if var_collapsed[v] && counts[var_names[v]] > 1
                var_collapsed[v] = false
                var_names[v] = Symbol(variable_name(base_id, p1_V[v]), sep_str,
                                      variable_name(strata_id, p2_V[v]))
            end
        end
    end

    strat_id = InfluenceDiagram()
    variable_map = Dict{Tuple{Symbol,Symbol},Symbol}()
    for v in 1:nV
        v1, v2 = p1_V[v], p2_V[v]
        add_part!(strat_id, :Variable; variable_name=var_names[v],
                  space_ref=subpart(base_id, v1, :space_ref))
        variable_map[(variable_name(base_id, v1), variable_name(strata_id, v2))] = var_names[v]
    end

    # 2. States
    for s in 1:nparts(P, :State)
        s1 = p1_S[s]
        add_part!(strat_id, :State; state_variable=subpart(P, s, :state_variable),
                  state_name=subpart(base_id, s1, :state_name),
                  state_position=subpart(base_id, s1, :state_position))
    end
    for v in 1:nV
        sids = collect(incident(strat_id, v, :state_variable))
        positions = sort(Int[subpart(strat_id, s, :state_position) for s in sids])
        if positions != 1:length(sids)
            sort!(sids; by=s -> (subpart(strat_id, s, :state_position), s))
            for (pos, s) in enumerate(sids)
                set_subpart!(strat_id, s, :state_position, pos)
            end
        end
    end

    # 3. Mechanisms
    nM = nparts(P, :Mechanism)
    mechanism_map = Dict{Tuple{Symbol,Symbol},Symbol}()
    for m in 1:nM
        m1, m2 = p1_M[m], p2_M[m]
        tv = subpart(P, m, :target)
        base_vname = variable_name(base_id, p1_V[tv])
        base_mname = mechanism_name(base_id, m1)
        stratum_name = variable_name(strata_id, p2_V[tv])
        mname = _strat_mech_name(base_mname, base_vname, var_names[tv], stratum_name,
                                 sep_str, var_collapsed[tv])
        kref = _strat_ref(subpart(base_id, m1, :kernel_ref), stratum_name, sep_str,
                          var_collapsed[tv])
        add_part!(strat_id, :Mechanism; target=tv, mechanism_name=mname, kernel_ref=kref)
        mechanism_map[(base_mname, variable_name(strata_id, target(strata_id, m2)))] = mname
    end

    # 4. Inputs
    nI = nparts(P, :Input)
    in_pos = Vector{Int}(undef, nI)
    for m in 1:nM
        eids = collect(incident(P, m, :input_mechanism))
        tgt_stratum = p2_V[subpart(P, m, :target)]
        sort!(eids;
              by=e -> (subpart(base_id, p1_I[e], :input_position),
                       p2_V[subpart(P, e, :input_variable)] == tgt_stratum ? 0 : 1,
                       p2_V[subpart(P, e, :input_variable)],
                       subpart(strata_id, p2_I[e], :input_position), e))
        for (pos, e) in enumerate(eids)
            in_pos[e] = pos
        end
    end
    for e in 1:nI
        add_part!(strat_id, :Input; input_mechanism=subpart(P, e, :input_mechanism),
                  input_variable=subpart(P, e, :input_variable), input_position=in_pos[e])
    end

    # 5. Decisions
    nD = nparts(P, :Decision)
    decision_map = Dict{Tuple{Symbol,Symbol},Symbol}()
    for d in 1:nD
        d1, d2 = p1_D[d], p2_D[d]
        dv = subpart(P, d, :decision_variable)
        base_dname = decision_name(base_id, d1)
        base_vname = variable_name(base_id, decision_variable(base_id, d1))
        stratum_name = variable_name(strata_id, p2_V[dv])
        dname = if var_collapsed[dv]
            base_dname
        elseif base_dname == base_vname
            var_names[dv]
        else
            Symbol(base_dname, sep_str, stratum_name)
        end
        add_part!(strat_id, :Decision; decision_variable=dv, decision_name=dname)
        decision_map[(base_dname, decision_name(strata_id, d2))] = dname
    end

    # 6. InformationInputs
    nInfo = nparts(P, :InformationInput)
    info_pos = Vector{Int}(undef, nInfo)
    for d in 1:nD
        eids = collect(incident(P, d, :information_decision))
        tgt_stratum = p2_V[subpart(P, d, :decision_variable)]
        sort!(eids;
              by=e -> (subpart(base_id, p1_Info[e], :information_position),
                       p2_V[subpart(P, e, :information_variable)] == tgt_stratum ? 0 : 1,
                       p2_V[subpart(P, e, :information_variable)],
                       subpart(strata_id, p2_Info[e], :information_position), e))
        for (pos, e) in enumerate(eids)
            info_pos[e] = pos
        end
    end
    for e in 1:nInfo
        add_part!(strat_id, :InformationInput;
                  information_decision=subpart(P, e, :information_decision),
                  information_variable=subpart(P, e, :information_variable),
                  information_position=info_pos[e])
    end

    # 7. Utilities
    nU = nparts(P, :Utility)
    util_collapsed = Vector{Bool}(undef, nU)
    util_names = Vector{Symbol}(undef, nU)
    for u in 1:nU
        u1, u2 = p1_U[u], p2_U[u]
        util_collapsed[u] = strata_utypes[u2] in singleton_utypes
        util_names[u] = _strat_var_name(utility_name(base_id, u1),
                                        utility_name(strata_id, u2), sep_str,
                                        util_collapsed[u])
    end
    if collapse_shared && allunique(utility_names(base_id)) && !allunique(util_names)
        counts = Dict{Symbol,Int}()
        for nm in util_names
            counts[nm] = get(counts, nm, 0) + 1
        end
        for u in 1:nU
            if util_collapsed[u] && counts[util_names[u]] > 1
                util_collapsed[u] = false
                util_names[u] = Symbol(utility_name(base_id, p1_U[u]), sep_str,
                                       utility_name(strata_id, p2_U[u]))
            end
        end
    end

    utility_map = Dict{Tuple{Symbol,Symbol},Symbol}()
    for u in 1:nU
        u1, u2 = p1_U[u], p2_U[u]
        stratum_uname = utility_name(strata_id, u2)
        uref = _strat_ref(subpart(base_id, u1, :utility_ref), stratum_uname, sep_str,
                          util_collapsed[u])
        add_part!(strat_id, :Utility; utility_name=util_names[u], utility_ref=uref)
        utility_map[(utility_name(base_id, u1), stratum_uname)] = util_names[u]
    end

    # 8. UtilityInputs
    nUI = nparts(P, :UtilityInput)
    ui_pos = Vector{Int}(undef, nUI)
    for u in 1:nU
        eids = collect(incident(P, u, :utility_node))
        u_stratum_name = utility_name(strata_id, p2_U[u])
        sort!(eids;
              by=e -> (subpart(base_id, p1_UI[e], :utility_position),
                       variable_name(strata_id, p2_V[subpart(P, e, :utility_variable)]) ==
                       u_stratum_name ? 0 : 1,
                       p2_V[subpart(P, e, :utility_variable)],
                       subpart(strata_id, p2_UI[e], :utility_position), e))
        for (pos, e) in enumerate(eids)
            ui_pos[e] = pos
        end
    end
    for e in 1:nUI
        add_part!(strat_id, :UtilityInput; utility_node=subpart(P, e, :utility_node),
                  utility_variable=subpart(P, e, :utility_variable),
                  utility_position=ui_pos[e])
    end

    # 9. DecisionPrecedence
    for p in 1:nparts(P, :DecisionPrecedence)
        add_part!(strat_id, :DecisionPrecedence; earlier=subpart(P, p, :earlier),
                  later=subpart(P, p, :later))
    end

    if model.diagram isa OpenInfluenceDiagram
        strata_order = collect(parts(strata_id, :Variable))
        in_ids, in_base_pos = _lift_foot_ids(nV, p1_V, p2_V, input_variables(model.diagram),
                                             strata_order)
        out_ids, out_base_pos = _lift_foot_ids(nV, p1_V, p2_V,
                                               output_variables(model.diagram),
                                               strata_order)
        base_in_obs = input_observability(model.diagram)
        base_out_obs = output_observability(model.diagram)
        in_flags = Symbol[base_in_obs[i] for i in in_base_pos]
        out_flags = Symbol[base_out_obs[i] for i in out_base_pos]
        commutes = force(compose[cat](proj1, model.type_map)) ==
                   force(compose[cat](proj2, strata.type_map))
        ev = IDEvent(:stratify, :pullback, variable_names(strata_id);
                     witness=(base_summary=_diagram_summary(base_id),
                              strata_summary=_diagram_summary(strata_id),
                              pullback_summary=_diagram_summary(strat_id),
                              commutes=commutes,
                              inputs=Symbol[variable_name(strat_id, v) for v in in_ids],
                              outputs=Symbol[variable_name(strat_id, v) for v in out_ids]),
                     note="stratified via 9-sort Catlab pullback")
        hist = vcat(history(model.diagram), [ev])
        strat_revealed = Set{Tuple{Int,Int}}()
        if !isempty(model.diagram.revealed_reads)
            hidden_s = _hidden_input_set(in_ids, in_flags)
            for d in 1:nD, v in decision_information(strat_id, d)
                v in hidden_s || continue
                (p1_D[d], p1_V[v]) in model.diagram.revealed_reads &&
                    push!(strat_revealed, (d, v))
            end
        end
        out_open = OpenInfluenceDiagram(_cospan(strat_id, in_ids, out_ids), in_flags,
                                        out_flags, hist, strat_revealed)
        validate &&
            BayesianNetworks.validate(out_open;
                                      unique_names=_unique_named(base_id) &&
                                                   _unique_named(strata_id))
        return StratifiedInfluenceDiagram(out_open, pb, proj1, proj2, type_net,
                                          variable_map, mechanism_map, decision_map,
                                          utility_map, sep_str)
    end

    if validate
        base_closed = all(v -> has_mechanism(base_id, v) || is_decision(base_id, v),
                          variables(base_id))
        BayesianNetworks.validate(strat_id; closed=base_closed,
                                  unique_names=_unique_named(base_id) &&
                                               _unique_named(strata_id))
    end
    return StratifiedInfluenceDiagram(strat_id, pb, proj1, proj2, type_net, variable_map,
                                      mechanism_map, decision_map, utility_map, sep_str)
end

function stratify(diag::Union{InfluenceDiagram,OpenInfluenceDiagram},
                  strata::TypedInfluenceDiagram, type_map::ACSetTransformation;
                  sep::AbstractString="_", validate::Bool=true, collapse_shared::Bool=true)
    return stratify(TypedInfluenceDiagram(diag, strata.type_net, type_map), strata; sep=sep,
                    validate=validate, collapse_shared=collapse_shared)
end

function stratify(diag::Union{InfluenceDiagram,OpenInfluenceDiagram},
                  strata::TypedInfluenceDiagram, type_spec::NamedTuple;
                  sep::AbstractString="_", validate::Bool=true, collapse_shared::Bool=true)
    tm = typed_influence_diagram(diag, strata.type_net;
                                 variable_types=get(type_spec, :variable_types,
                                                    Dict{Symbol,Symbol}()),
                                 input_types=get(type_spec, :input_types, Dict()),
                                 decision_types=get(type_spec, :decision_types,
                                                    Dict{Symbol,Symbol}()),
                                 info_types=get(type_spec, :info_types, Dict()),
                                 utility_types=get(type_spec, :utility_types,
                                                   Dict{Symbol,Symbol}()),
                                 utility_input_types=get(type_spec, :utility_input_types,
                                                         Dict()),
                                 precedence_types=get(type_spec, :precedence_types, Dict()),
                                 default_variable_type=get(type_spec,
                                                           :default_variable_type, nothing),
                                 default_edge_type=get(type_spec, :default_edge_type,
                                                       nothing))
    return stratify(tm, strata; sep=sep, validate=validate,
                    collapse_shared=collapse_shared)
end

function stratify(diag::Union{InfluenceDiagram,OpenInfluenceDiagram},
                  strata::TypedInfluenceDiagram, type_spec::AbstractDict;
                  sep::AbstractString="_", validate::Bool=true, collapse_shared::Bool=true)
    K = keytype(type_spec)
    if K <: Pair || (K === Any && !isempty(type_spec) && first(keys(type_spec)) isa Pair)
        tm = typed_influence_diagram(diag, strata.type_net; input_types=type_spec)
    else
        tm = typed_influence_diagram(diag, strata.type_net; variable_types=type_spec)
    end
    return stratify(tm, strata; sep=sep, validate=validate,
                    collapse_shared=collapse_shared)
end

function stratify(diag::Union{InfluenceDiagram,OpenInfluenceDiagram},
                  strata::AbstractVector{Symbol};
                  coupled_edges::AbstractVector{<:Pair{Symbol,Symbol}}=Pair{Symbol,Symbol}[],
                  coupling::AbstractVector{<:Pair{Symbol,Symbol}}=Pair{Symbol,Symbol}[],
                  info_coupled_edges::AbstractVector{<:Pair{Symbol,Symbol}}=Pair{Symbol,
                                                                                 Symbol}[],
                  info_coupling::AbstractVector{<:Pair{Symbol,Symbol}}=Pair{Symbol,Symbol}[],
                  shared_variables::AbstractVector{Symbol}=Symbol[],
                  shared_utilities::AbstractVector{Symbol}=Symbol[],
                  decision_order::Symbol=:sequential, sep::AbstractString="_",
                  validate::Bool=true, collapse_shared::Bool=true,
                  self_coupling::Bool=true)
    isempty(strata) && throw(ArgumentError("stratify: strata must be non-empty"))
    allunique(strata) ||
        throw(ArgumentError("stratify: strata names must be unique, got $(collect(strata))"))
    id = _base_id(diag)
    for sv in shared_variables
        has_variable(id, sv) || throw(UnknownVariableError(sv))
    end
    for su in shared_utilities
        utility_id(id, su)
    end

    has_shared = !isempty(shared_variables) || !isempty(shared_utilities)
    has_coupled = !isempty(coupled_edges) || !isempty(coupling)
    has_info_coupled = !isempty(info_coupled_edges) || !isempty(info_coupling)

    vtypes = has_shared ? [:local, :regional] : [:local]
    etypes = Pair{Symbol,Pair{Symbol,Symbol}}[:within => (:local => :local)]
    has_coupled && push!(etypes, :coupled => (:local => :local))
    if has_shared
        push!(etypes, :regional_within => (:regional => :regional))
        push!(etypes, :regional_to_local => (:regional => :local))
        push!(etypes, :local_to_regional => (:local => :regional))
    end

    info_etypes = Pair{Symbol,Pair{Symbol,Symbol}}[:within => (:local => :local)]
    has_info_coupled && push!(info_etypes, :info_coupled => (:local => :local))
    if has_shared
        push!(info_etypes, :regional_within => (:regional => :regional))
        push!(info_etypes, :regional_to_local => (:regional => :local))
        push!(info_etypes, :local_to_regional => (:local => :regional))
    end

    prec_etypes = Pair{Symbol,Pair{Symbol,Symbol}}[:prec_within => (:local => :local),
                                                   :prec_sequential => (:local => :local)]
    if has_shared
        push!(prec_etypes, :prec_within_regional => (:regional => :regional))
        push!(prec_etypes, :prec_regional_to_local => (:regional => :local))
        push!(prec_etypes, :prec_local_to_regional => (:local => :regional))
    end

    type_net = id_type_net(; variable_types=vtypes, edge_types=etypes,
                           info_edge_types=info_etypes, precedence_types=prec_etypes)

    var_assign = Dict{Symbol,Symbol}(sv => :regional for sv in shared_variables)
    in_assign = Dict{Pair{Symbol,Symbol},Symbol}(p => :coupled for p in coupled_edges)
    info_assign = Dict{Pair{Symbol,Symbol},Symbol}(p => :info_coupled
                                                   for p in info_coupled_edges)
    util_assign = Dict{Symbol,Symbol}(su => :regional for su in shared_utilities)
    typed_model = typed_influence_diagram(diag, type_net; variable_types=var_assign,
                                          input_types=in_assign, info_types=info_assign,
                                          utility_types=util_assign,
                                          default_variable_type=:local,
                                          default_edge_type=:within)

    c_dict = has_coupled ?
             Dict{Symbol,Vector{Pair{Symbol,Symbol}}}(:coupled => collect(Pair{Symbol,
                                                                               Symbol},
                                                                          coupling)) :
             Dict{Symbol,Vector{Pair{Symbol,Symbol}}}()
    ic_dict = has_info_coupled ?
              Dict{Symbol,Vector{Pair{Symbol,Symbol}}}(:info_coupled =>
                                                           collect(Pair{Symbol,
                                                                        Symbol},
                                                                   info_coupling)) :
              Dict{Symbol,Vector{Pair{Symbol,Symbol}}}()
    shared_nodes = has_shared ?
                   Pair{Symbol,Symbol}[_fresh_shared_node_name(strata) => :regional] :
                   Pair{Symbol,Symbol}[]

    typed_strata = stratum_influence_diagram(strata, type_net; coupling=c_dict,
                                             info_coupling=ic_dict,
                                             decision_order=decision_order,
                                             shared_nodes=shared_nodes, local_type=:local,
                                             self_coupling=self_coupling)
    return stratify(typed_model, typed_strata; sep=sep, validate=validate,
                    collapse_shared=collapse_shared)
end

# Kernel and additive utility lifting
#####################################

function lift_kernels(strat::StratifiedInfluenceDiagram,
                      kernels::AbstractDict{Symbol,<:FiniteKernel}; kwargs...)
    return _lift_kernels(_base_id(strat.diagram), strat.variable_map, kernels; kwargs...)
end

function lift_kernels(strat::StratifiedInfluenceDiagram, m::InfluenceDiagramModel;
                      kwargs...)
    return lift_kernels(strat, _extract_model_kernels(bayes_model(m)); kwargs...)
end

function _resolve_utility_weight(base_uname::Symbol, stratum_k::Symbol, strat_uname::Symbol,
                                 weights)
    weights === nothing && return 1
    if weights isa Real
        isfinite(weights) ||
            throw(ArgumentError("lift_utilities: weight must be finite, got $weights"))
        return weights
    end
    if weights isa AbstractDict
        w = if haskey(weights, (base_uname, stratum_k))
            weights[(base_uname, stratum_k)]
        elseif haskey(weights, strat_uname)
            weights[strat_uname]
        elseif haskey(weights, stratum_k)
            weights[stratum_k]
        else
            1
        end
        (w isa Real && isfinite(w)) ||
            throw(ArgumentError("lift_utilities: weight for ($base_uname, $stratum_k) must be a finite real, got $(repr(w))"))
        return w
    end
    return throw(ArgumentError("lift_utilities: unsupported weights type $(typeof(weights))"))
end

function _resolve_base_utility(base_uname::Symbol, stratum_k::Symbol, strat_uname::Symbol,
                               utilities::AbstractDict{Symbol,<:AbstractUtility},
                               per_stratum::AbstractDict)
    if haskey(per_stratum, stratum_k) && per_stratum[stratum_k] isa AbstractDict &&
       haskey(per_stratum[stratum_k], base_uname)
        return per_stratum[stratum_k][base_uname]
    elseif haskey(per_stratum, (base_uname, stratum_k))
        return per_stratum[(base_uname, stratum_k)]
    elseif haskey(per_stratum, strat_uname)
        return per_stratum[strat_uname]
    elseif haskey(utilities, base_uname)
        return utilities[base_uname]
    end
    return throw(MissingUtilityError(base_uname, NoRef()))
end

function _scale_tabular_utility(axes::Vector{FiniteAxis}, table::AbstractArray{T},
                                w::Real) where {T<:Real}
    scaled = w == 1 ? copy(table) : w .* table
    if T <: Rational && w isa Union{Integer,Rational}
        S = promote_type(T, typeof(Rational(w)))
        return TabularUtility{S}(axes, convert(Array{S}, scaled))
    end
    return TabularUtility(axes, scaled)
end

"""
    lift_utilities(strat::StratifiedInfluenceDiagram,
                   utilities::AbstractDict{Symbol,<:AbstractUtility};
                   weights = nothing, per_stratum = Dict()) -> Dict{Symbol,AbstractUtility}
    lift_utilities(strat::StratifiedInfluenceDiagram, m::InfluenceDiagramModel;
                   weights = nothing, per_stratum = Dict()) -> Dict{Symbol,AbstractUtility}

Lift base utilities (`TabularUtility` or `FunctionUtility`) additively onto every
stratified utility node `(u, k)` in `strat.utility_map`, multiplying each stratum utility
by its weight `w_k` (resolved from `weights[(u, k)]`, `weights[strat_u]`, `weights[k]`, a
scalar `weights`, or exact `1` when omitted).

Exact `Rational` element types of `TabularUtility` tables are preserved whenever both the
input table and weight are exact (`Rational` or `Integer`). Because `InfluenceDiagrams`
sums all utility nodes, the total stratified utility is automatically
`U_strat(x) = Σ_k w_k U_k(x_k)`.
"""
function lift_utilities(strat::StratifiedInfluenceDiagram,
                        utilities::AbstractDict{Symbol,<:AbstractUtility}; weights=nothing,
                        per_stratum::AbstractDict=Dict())
    id = _base_id(strat.diagram)
    rev_var = Dict{Symbol,Tuple{Symbol,Symbol}}(sv => key
                                                for (key, sv) in strat.variable_map)
    rev_util = Dict{Symbol,Tuple{Symbol,Symbol}}(su => key
                                                 for (key, su) in strat.utility_map)
    out = Dict{Symbol,AbstractUtility}()

    for uid in InfluenceDiagrams.utilities(id)
        strat_uname = utility_name(id, uid)
        haskey(rev_util, strat_uname) ||
            throw(ArgumentError("lift_utilities: stratified utility :$strat_uname missing from utility_map"))
        base_uname, stratum_k = rev_util[strat_uname]
        w = _resolve_utility_weight(base_uname, stratum_k, strat_uname, weights)
        base_u = _resolve_base_utility(base_uname, stratum_k, strat_uname, utilities,
                                       per_stratum)
        strat_axes = FiniteAxis[axis(id, v) for v in utility_scope(id, uid)]
        strat_scope_names = Symbol[a.name for a in strat_axes]

        # Pre-stratified utility supplied directly via per_stratum.
        if scope(base_u) == strat_scope_names
            if base_u isa TabularUtility
                out[strat_uname] = _scale_tabular_utility(strat_axes, base_u.table, w)
            elseif base_u isa FunctionUtility
                f = base_u.f
                out[strat_uname] = FunctionUtility(strat_scope_names,
                                                   (args...) -> w * f(args...))
            else
                throw(ArgumentError("lift_utilities: unsupported utility type $(typeof(base_u))"))
            end
            continue
        end

        base_scope = scope(base_u)
        groups = Dict{Symbol,Vector{Int}}()
        for (j, sv) in enumerate(strat_scope_names)
            bv, _ = rev_var[sv]
            push!(get!(groups, bv, Int[]), j)
        end
        if Set(keys(groups)) != Set(base_scope)
            throw(ArgumentError("lift_utilities: stratified utility :$strat_uname has base scope $(sort!(collect(keys(groups)))) but utility :$base_uname expects $(sort!(copy(base_scope)))"))
        end
        if any(bp -> length(groups[bp]) != 1, base_scope)
            multi = [bp for bp in base_scope if length(groups[bp]) != 1]
            throw(ArgumentError("lift_utilities: stratified utility :$strat_uname has multiple stratum copies for scope variable(s) $multi; supply an explicit override via per_stratum"))
        end

        perm = Int[only(groups[bv]) for bv in base_scope]
        if base_u isa TabularUtility
            tab = perm == collect(1:length(perm)) ? base_u.table :
                  permutedims(base_u.table, invperm(perm))
            out[strat_uname] = _scale_tabular_utility(strat_axes, tab, w)
        elseif base_u isa FunctionUtility
            f = base_u.f
            nsc = length(perm)
            lifted_f = perm == collect(1:nsc) ? ((args...) -> w * f(args...)) :
                       ((args...) -> w * f(ntuple(b -> args[perm[b]], nsc)...))
            out[strat_uname] = FunctionUtility(strat_scope_names, lifted_f)
        else
            throw(ArgumentError("lift_utilities: unsupported utility type $(typeof(base_u))"))
        end
    end
    return out
end

function lift_utilities(strat::StratifiedInfluenceDiagram, m::InfluenceDiagramModel;
                        kwargs...)
    return lift_utilities(strat, bound_utilities(m); kwargs...)
end

# Full InfluenceDiagramModel stratification
###########################################

"""
    stratify_with_witness(model::InfluenceDiagramModel, strata_or_typed, args...;
                          template = :independent, per_stratum = Dict(),
                          utility_per_stratum = Dict(), weights = nothing,
                          kernel_weights = nothing, utility_weights = nothing,
                          pool_fn = nothing, coupling_fn = nothing,
                          coupling_strength = 0.5, no_forgetting = false,
                          note = "", atol = DEFAULT_ATOL,
                          kwargs...) -> Tuple{InfluenceDiagramModel, StratifiedInfluenceDiagram}

Stratify `model` (diagram, chance kernels, additive utilities and evidence) and return both
the stratified `InfluenceDiagramModel` (with a `:stratify` `ModelEvent` appended to its
`history`) and its [`StratifiedInfluenceDiagram`](@ref) pullback witness.
"""
function stratify_with_witness(model::InfluenceDiagramModel, strata_or_typed, args...;
                               template::Symbol=:independent,
                               per_stratum::AbstractDict=Dict(),
                               utility_per_stratum::AbstractDict=Dict(), weights=nothing,
                               kernel_weights=nothing, utility_weights=nothing,
                               pool_fn=nothing, coupling_fn=nothing,
                               coupling_strength::Real=0.5, no_forgetting::Bool=false,
                               note::AbstractString="", atol::Real=DEFAULT_ATOL, kwargs...)
    strat = stratify(syntax(model), strata_or_typed, args...; kwargs...)
    strat_id = strat.diagram
    out = InfluenceDiagramModel(strat_id)

    kw_eff = kernel_weights === nothing ? weights : kernel_weights
    uw_eff = utility_weights === nothing ? weights : utility_weights

    base_ks = _extract_model_kernels(bayes_model(model))
    if !isempty(base_ks) && has_semantics(model)
        lifted_ks = lift_kernels(strat, base_ks; template=template, per_stratum=per_stratum,
                                 weights=kw_eff, pool_fn=pool_fn, coupling_fn=coupling_fn,
                                 coupling_strength=coupling_strength, atol=atol)
        for mech in mechanisms(strat_id)
            kernel_ref(strat_id, mech) isa PointMassRef && continue
            vname = variable_name(strat_id, target(strat_id, mech))
            haskey(lifted_ks, vname) || continue
            out = bind_kernel(out, vname => lifted_ks[vname]; atol=atol)
        end
    end

    base_us = bound_utilities(model)
    if !isempty(base_us) && isempty(missing_utilities(model))
        lifted_us = lift_utilities(strat, base_us; weights=uw_eff,
                                   per_stratum=utility_per_stratum)
        for uid in InfluenceDiagrams.utilities(strat_id)
            uname = utility_name(strat_id, uid)
            haskey(lifted_us, uname) || continue
            out = bind_utility(out, uname => lifted_us[uname])
        end
    end

    if !isempty(evidence(model))
        ev_pairs = Pair{Symbol,Symbol}[]
        for ((bv, _), sv) in strat.variable_map
            haskey(evidence(model), bv) && push!(ev_pairs, sv => evidence(model)[bv])
        end
        sort!(ev_pairs; by=first)
        isempty(ev_pairs) || (out = observe(out, ev_pairs))
    end

    if no_forgetting
        out = with_no_forgetting(out)
    end

    default_note = "stratified via 9-sort pullback (template=$(template), " *
                   "variables=$(nparts(syntax(out), :Variable)), " *
                   "decisions=$(nparts(syntax(out), :Decision)), " *
                   "utilities=$(nparts(syntax(out), :Utility)))"
    ev_note = isempty(note) ? default_note : String(note)
    ev = ModelEvent(:stratify, :model, nothing, nothing; note=ev_note)
    bm = BayesModel(bayes_model(out); history=vcat(history(model), [ev]))
    out = InfluenceDiagramModel(bm; utilities=bound_utilities(out), strategy=strategy(out))

    base_closed = all(v -> has_mechanism(syntax(model), v) || is_decision(syntax(model), v),
                      variables(syntax(model)))
    validate(out; closed=base_closed,
             semantics=has_semantics(model) && isempty(missing_utilities(model)),
             atol=atol)
    return out, strat
end

function stratify(model::InfluenceDiagramModel, strata_or_typed, args...; kwargs...)
    return first(stratify_with_witness(model, strata_or_typed, args...; kwargs...))
end
