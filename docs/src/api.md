# API Reference

Every exported name of `CategoricalBayesianNetworks.jl` and `InfluenceDiagrams.jl` is
re-exported, among them the Catlab names those packages re-export (`apex`, `legs`, `feet`,
`dom`, `codom`, `compose`, `otimes`, `munit`, `id`, `oapply`, `@relation`) and every exception
type of the lower packages, as the same bindings. Those names are documented by their
packages. This page documents the names this package defines, and the methods it adds to
the re-exported functions: among them `compose`, `otimes`, `dom`, `codom`, `isapprox` and
`kernel` on a [`RewardKernel`](@ref), `interpret` on an open influence diagram,
`optimize` on a closed composite, and 9-sort pullback stratification
([`SchInfluenceDiagramStruct`](@ref), [`InfluenceDiagramStruct`](@ref),
[`unlabel_influence_diagram`](@ref), [`TypedInfluenceDiagram`](@ref),
[`id_type_net`](@ref), [`typed_influence_diagram`](@ref),
[`stratum_influence_diagram`](@ref), [`StratifiedInfluenceDiagram`](@ref),
[`lift_utilities`](@ref), and methods on `stratify`, `stratify_with_witness` and
`lift_kernels`).

```@autodocs
Modules = [CategoricalInfluenceDiagrams]
```
