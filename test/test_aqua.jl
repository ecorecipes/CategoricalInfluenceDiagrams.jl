using Aqua
using CategoricalBayesianNetworks: MechanismBox, Open
using CategoricalInfluenceDiagrams
using InfluenceDiagrams: AbstractInfluenceDiagram, InfluenceDiagramModel,
    InfluenceDiagramUntyped
using Test

@testset "Aqua.jl" begin
    # CategoricalInfluenceDiagrams is the Catlab-enabled decision layer over the
    # sibling ecorecipes packages InfluenceDiagrams (kept Catlab-free by ADR 0009)
    # and CategoricalBayesianNetworks (which has no decision stack), so it
    # intentionally defines methods on those sibling types and on `Open`.
    Aqua.test_all(
        CategoricalInfluenceDiagrams;
        piracies = (
            treat_as_own = [
                AbstractInfluenceDiagram,
                InfluenceDiagramUntyped,
                InfluenceDiagramModel,
                MechanismBox,
                Open,
            ],
        ),
    )
end
