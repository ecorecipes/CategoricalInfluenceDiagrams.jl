"""
Directed wiring diagrams for influence diagrams, mirroring
`CategoricalBayesianNetworks.jl/src/wiring.jl`.

An `InfluenceDiagram` or [`OpenInfluenceDiagram`](@ref) is rendered as a typed Catlab
`WiringDiagram` over `ThCopyDiscardCategory.Meta.T` ([`InfluenceWiringDiagram`](@ref)):

- ports carry `VariablePort`s (variable name, ordered states, and `space_ref`);
- chance mechanisms become `MechanismBox`es (parents in `input_position` order → target);
- decisions become [`DecisionBox`](@ref)es (information inputs in `information_position`
  order → action variable, carrying any explicit `DecisionPrecedence` targets);
- utilities become [`UtilityBox`](@ref)es (scope variables in `utility_position` order →
  empty output port list, reflecting that utilities are scalar reward effects `⊗ scope → I`
  and never parents).

`from_wiring_diagram` inverts `to_wiring_diagram` losslessly on this round-trip subset,
reconstructing an isomorphic `InfluenceDiagram` together with its open interface port
names `(id, inputs, outputs)`.
"""

# Box values and wiring diagram type
####################################

"""
    DecisionBox(name::Symbol, precedes::Vector{Symbol} = Symbol[])

The value carried by a decision box in an [`InfluenceWiringDiagram`](@ref): the decision's
name and the names of any decisions explicitly ordered after it by `DecisionPrecedence`
rows. The box's input ports are the decision's information inputs (in
`information_position` order) and its single output port is its action variable.
"""
struct DecisionBox
    name::Symbol
    precedes::Vector{Symbol}
    function DecisionBox(name::Symbol, precedes::AbstractVector{Symbol} = Symbol[])
        return new(name, collect(Symbol, precedes))
    end
end

function Base.:(==)(a::DecisionBox, b::DecisionBox)
    return a.name == b.name && a.precedes == b.precedes
end
function Base.hash(b::DecisionBox, h::UInt)
    return hash(b.precedes, hash(b.name, hash(:DecisionBox, h)))
end
Base.show(io::IO, b::DecisionBox) = print(io, b.name)
box_label(::MIME, b::DecisionBox) = string(b.name)

"""
    UtilityBox(name::Symbol, utility_ref::KernelRef = NoRef())

The value carried by a utility box in an [`InfluenceWiringDiagram`](@ref): the utility
node's name and its `utility_ref`. The box's input ports are its scope variables (in
`utility_position` order) and its output port list is empty (`VariablePort[]`), reflecting
that utilities are scalar effects in `ThCopyDiscardCategory` and never parent variables.
"""
struct UtilityBox
    name::Symbol
    utility_ref::KernelRef
end

UtilityBox(name::Symbol) = UtilityBox(name, NoRef())

function Base.:(==)(a::UtilityBox, b::UtilityBox)
    return a.name == b.name && a.utility_ref == b.utility_ref
end
function Base.hash(b::UtilityBox, h::UInt)
    return hash(b.utility_ref, hash(b.name, hash(:UtilityBox, h)))
end
Base.show(io::IO, b::UtilityBox) = print(io, b.name)
box_label(::MIME, b::UtilityBox) = string(b.name)

"""
    InfluenceWiringDiagram

The directed wiring diagram type built by
[`to_wiring_diagram`](@ref to_wiring_diagram(::AbstractInfluenceDiagram)):
`WiringDiagram{ThCopyDiscardCategory.Meta.T, VariablePort, Nothing, Union{MechanismBox, DecisionBox, UtilityBox}}`.
"""
const InfluenceWiringDiagram = WiringDiagram{
    ThCopyDiscardCategory.Meta.T, VariablePort,
    Nothing,
    Union{MechanismBox, DecisionBox, UtilityBox},
}

# Preserve concrete type parameters across `copy`, as for `BayesWiringDiagram`.
Base.copy(d::InfluenceWiringDiagram) = InfluenceWiringDiagram(copy(d.diagram), d.value)

# ACSet -> InfluenceWiringDiagram
#################################

function _info_topological_order(id::AbstractInfluenceDiagram)
    n = nparts(id, :Variable)
    raw_succ = _successors(id)
    indeg = zeros(Int, n)
    succ = [Int[] for _ in 1:n]
    for s in 1:n
        for t in unique(raw_succ[s])
            push!(succ[s], t)
            indeg[t] += 1
        end
    end
    ready = sort!(findall(==(0), indeg); rev = true)
    order = Int[]
    while !isempty(ready)
        v = pop!(ready)
        push!(order, v)
        for t in succ[v]
            indeg[t] -= 1
            if indeg[t] == 0
                push!(ready, t)
                sort!(ready; rev = true)
            end
        end
    end
    length(order) == n ||
        throw(
        CyclicBayesNetError(
            variable_name.(Ref(id), findall(>(0), indeg)),
            findall(>(0), indeg)
        )
    )
    return order
end

function _check_id_wiring_interface(
        id::AbstractInfluenceDiagram,
        in_ids::AbstractVector{Int}
    )
    seen = Dict{Int, Int}()
    dup = Int[]
    for (i, w) in enumerate(in_ids)
        haskey(seen, w) ? push!(dup, i) : (seen[w] = i)
    end
    isempty(dup) ||
        throw(InterfaceError(2, variable_name.(Ref(id), in_ids[dup]), in_ids[dup]))
    for w in unique(in_ids)
        for m in incident(id, w, :target)
            throw(
                DiagramInterfaceError(
                    2, variable_name(id, w), mechanism_name(id, m),
                    :mechanism
                )
            )
        end
        for d in incident(id, w, :decision_variable)
            throw(
                DiagramInterfaceError(
                    2, variable_name(id, w), decision_name(id, d),
                    :decision
                )
            )
        end
    end
    free = Int[
        v
            for v in parts(id, :Variable) if !haskey(seen, v) && !_has_generator(id, v)
    ]
    isempty(free) || throw(InterfaceError(3, variable_name.(Ref(id), free), free))
    return nothing
end

function _influence_wiring_diagram(
        id::AbstractInfluenceDiagram,
        in_ids::AbstractVector{Int},
        out_ids::AbstractVector{Int}
    )
    _check_id_wiring_interface(id, in_ids)
    _require_attributes(id; types = (:Ref,))

    d = InfluenceWiringDiagram(
        [VariablePort(id, v) for v in in_ids],
        [VariablePort(id, v) for v in out_ids]
    )
    source = Dict{Int, Port}()
    for (i, v) in enumerate(in_ids)
        source[v] = Port(input_id(d), OutputPort, i)
    end

    prec_map = Dict{Int, Vector{Symbol}}()
    for (e_dec, l_dec) in precedences(id)
        push!(get!(prec_map, e_dec, Symbol[]), decision_name(id, l_dec))
    end

    for v in _info_topological_order(id)
        mech = mechanism_of(id, v)
        if mech !== nothing
            ps = inputs(id, mech)
            b = add_box!(
                d,
                Box(
                    MechanismBox(mechanism_name(id, mech), kernel_ref(id, mech)),
                    [VariablePort(id, p) for p in ps], [VariablePort(id, v)]
                )
            )
            source[v] = Port(b, OutputPort, 1)
            for (i, p) in enumerate(ps)
                add_wire!(d, source[p] => Port(b, InputPort, i))
            end
            continue
        end
        dec = decision_of(id, v)
        if dec !== nothing
            info = decision_information(id, dec)
            precs = get(prec_map, dec, Symbol[])
            b = add_box!(
                d,
                Box(
                    DecisionBox(decision_name(id, dec), precs),
                    [VariablePort(id, p) for p in info], [VariablePort(id, v)]
                )
            )
            source[v] = Port(b, OutputPort, 1)
            for (i, p) in enumerate(info)
                add_wire!(d, source[p] => Port(b, InputPort, i))
            end
        end
    end

    for u in InfluenceDiagrams.utilities(id)
        sc = utility_scope(id, u)
        b = add_box!(
            d,
            Box(
                UtilityBox(utility_name(id, u), utility_ref(id, u)),
                [VariablePort(id, v) for v in sc], VariablePort[]
            )
        )
        for (i, v) in enumerate(sc)
            add_wire!(d, source[v] => Port(b, InputPort, i))
        end
    end

    for (j, v) in enumerate(out_ids)
        add_wire!(d, source[v] => Port(output_id(d), InputPort, j))
    end
    return d
end

"""
    to_wiring_diagram(id::AbstractInfluenceDiagram; inputs = nothing,
                      outputs = nothing) -> InfluenceWiringDiagram
    to_wiring_diagram(m::InfluenceDiagramModel; kwargs...) -> InfluenceWiringDiagram
    to_wiring_diagram(o::OpenInfluenceDiagram) -> InfluenceWiringDiagram

Convert an influence diagram, model, or [`OpenInfluenceDiagram`](@ref) into a typed
directed [`InfluenceWiringDiagram`](@ref) over `ThCopyDiscardCategory.Meta.T`:

- each chance mechanism becomes a `MechanismBox` (parents in `input_position` order →
  target variable);
- each decision becomes a [`DecisionBox`](@ref) (information inputs in
  `information_position` order → action variable, preserving explicit `DecisionPrecedence`
  targets);
- each utility node becomes a [`UtilityBox`](@ref) (scope variables in `utility_position`
  order → empty output ports);
- outer input and output ports carry `VariablePort`s for the open interface (defaulting on
  a bare `InfluenceDiagram` to generator-free variables as `inputs` and all remaining
  variables in causal-plus-information topological order as `outputs`).

Requires unique names (`validate(...; unique_names = true)`) and all `Ref` attributes set
(`MissingAttributeError` otherwise). Invert losslessly with
[`from_wiring_diagram`](@ref from_wiring_diagram(::InfluenceWiringDiagram)).
"""
function to_wiring_diagram(
        id::AbstractInfluenceDiagram;
        inputs::Union{Nothing, AbstractVector{Symbol}} = nothing,
        outputs::Union{Nothing, AbstractVector{Symbol}} = nothing
    )
    validate(id; unique_names = true)
    exog = Int[v for v in parts(id, :Variable) if !_has_generator(id, v)]
    in_ids = inputs === nothing ? exog : Int[variable_id(id, x) for x in inputs]
    in_set = Set(in_ids)
    out_ids = outputs === nothing ?
        Int[v for v in _info_topological_order(id) if !(v in in_set)] :
        Int[variable_id(id, x) for x in outputs]
    return _influence_wiring_diagram(id, in_ids, out_ids)
end

to_wiring_diagram(m::InfluenceDiagramModel; kw...) = to_wiring_diagram(syntax(m); kw...)

function to_wiring_diagram(o::OpenInfluenceDiagram)
    validate(o; unique_names = true)
    return _influence_wiring_diagram(apex(o), input_variables(o), output_variables(o))
end

# InfluenceWiringDiagram -> ACSet
#################################

function _id_port_variable(id::InfluenceDiagram, p, where_::Int, port::Int)
    p isa VariablePort ||
        throw(
        WiringDiagramError(
            :port_value, where_, port,
            "port carries $(repr(p)); a VariablePort is required"
        )
    )
    return add_variable!(id, p.name; states = p.states, space_ref = p.space_ref)
end

function _id_wired_source(
        d::WiringDiagram, id::InfluenceDiagram, source::Dict{Port, Int},
        target::Port, p
    )
    ws = in_wires(d, target)
    length(ws) == 1 ||
        throw(
        WiringDiagramError(
            :wires, target.box, target.port,
            "port receives $(length(ws)) wires; exactly one is required"
        )
    )
    v = source[only(ws).source]
    (p isa VariablePort && p == VariablePort(id, v)) ||
        throw(
        WiringDiagramError(
            :port_mismatch, target.box, target.port,
            "port name, states or space reference disagree with variable $(variable_name(id, v))"
        )
    )
    return v
end

"""
    from_wiring_diagram(d::InfluenceWiringDiagram) -> (InfluenceDiagram, inputs::Vector{Symbol}, outputs::Vector{Symbol})

Reconstruct an `InfluenceDiagram` and its interface variable names `(inputs, outputs)` from
an [`InfluenceWiringDiagram`](@ref), mirroring
`CategoricalBayesianNetworks.from_wiring_diagram`:

- every outer input port and every `MechanismBox` or [`DecisionBox`](@ref) output port
  defines a variable (requiring exactly one output port per mechanism/decision box and
  zero output ports per [`UtilityBox`](@ref));
- every `MechanismBox` defines a chance mechanism with its wired parents in port order;
- every [`DecisionBox`](@ref) defines a decision with its wired information inputs in port
  order and any explicit `DecisionPrecedence` rows recorded in `precedes`;
- every [`UtilityBox`](@ref) defines a utility node with its wired scope in port order.

The reconstructed diagram is validated with `unique_names = true`, giving a lossless
structural round-trip:
`is_isomorphic(first(from_wiring_diagram(to_wiring_diagram(id))), id) == true`.
Malformed diagrams raise `WiringDiagramError`.
"""
function from_wiring_diagram(d::InfluenceWiringDiagram)
    id = InfluenceDiagram()
    source = Dict{Port, Int}()
    for (i, p) in enumerate(input_ports(d))
        source[Port(input_id(d), OutputPort, i)] = _id_port_variable(id, p, input_id(d), i)
    end
    for b in box_ids(d)
        bx = box(d, b)
        bx isa Box ||
            throw(
            WiringDiagramError(
                :box, b, 0,
                "box is a $(nameof(typeof(bx))); only atomic boxes are supported"
            )
        )
        val = bx.value
        outs = output_ports(bx)
        if val isa Union{MechanismBox, DecisionBox}
            length(outs) == 1 ||
                throw(
                WiringDiagramError(
                    :outputs, b, length(outs),
                    "box $(val.name) has $(length(outs)) output ports; exactly one is required"
                )
            )
            source[Port(b, OutputPort, 1)] = _id_port_variable(id, only(outs), b, 1)
        elseif val isa UtilityBox
            isempty(outs) ||
                throw(
                WiringDiagramError(
                    :outputs, b, length(outs),
                    "utility box $(val.name) has $(length(outs)) output ports; utilities must have zero outputs"
                )
            )
        else
            throw(
                WiringDiagramError(
                    :box_value, b, 0,
                    "box carries $(repr(val)); a MechanismBox, DecisionBox, or UtilityBox is required"
                )
            )
        end
    end

    # Pass 2: mechanisms, decisions, and utilities.
    for b in box_ids(d)
        bx = box(d, b)
        val = bx.value
        in_vars = Int[
            _id_wired_source(d, id, source, Port(b, InputPort, i), p)
                for (i, p) in enumerate(input_ports(bx))
        ]
        if val isa MechanismBox
            add_mechanism!(
                id, source[Port(b, OutputPort, 1)]; inputs = in_vars,
                name = val.name, kernel_ref = val.kernel_ref
            )
        elseif val isa DecisionBox
            add_decision!(
                id, source[Port(b, OutputPort, 1)]; information = in_vars,
                name = val.name
            )
        elseif val isa UtilityBox
            add_utility!(id, val.name; scope = in_vars, utility_ref = val.utility_ref)
        end
    end

    # Pass 3: explicit decision precedence rows.
    for b in box_ids(d)
        val = box(d, b).value
        if val isa DecisionBox
            for later_name in val.precedes
                add_precedence!(id, val.name => later_name)
            end
        end
    end

    ins = Symbol[
        variable_name(id, source[Port(input_id(d), OutputPort, i)])
            for i in eachindex(input_ports(d))
    ]
    outs = Symbol[
        variable_name(
            id,
            _id_wired_source(
                d, id, source,
                Port(output_id(d), InputPort, j), p
            )
        )
            for (j, p) in enumerate(output_ports(d))
    ]
    validate(id; unique_names = true)
    return id, ins, outs
end

"""
    to_graphviz(d::InfluenceWiringDiagram; orientation = LeftToRight, labels = true, kwargs...) -> Catlab.Graphics.Graphviz.Graph

Draw an [`InfluenceWiringDiagram`](@ref) with Catlab's Graphviz renderer for directed
wiring diagrams: mechanism, decision and utility boxes carry their names and wires carry
their variable names.
"""
function to_graphviz(
        d::InfluenceWiringDiagram; orientation::LayoutOrientation = LeftToRight,
        labels::Bool = true, kw...
    )
    return Graphics.to_graphviz(d; orientation = orientation, labels = labels, kw...)
end
