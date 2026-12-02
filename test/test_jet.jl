using JET
using CategoricalInfluenceDiagrams
using Test

@testset "JET static analysis" begin
    JET.test_package(
        CategoricalInfluenceDiagrams;
        target_modules = (CategoricalInfluenceDiagrams,),
        toplevel_logger = nothing,
    )
end
