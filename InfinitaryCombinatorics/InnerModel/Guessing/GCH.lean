import InfinitaryCombinatorics.InnerModel.Guessing.Parts
import InfinitaryCombinatorics.InnerModel.Guessing.Ladders
import YesMetaZFC.SetTheory.GeneralizedContinuum
import YesMetaZFC.SetTheory.Card.PowerFunction

/-! # GCH supplies both the local meeting family and the arithmetic

For meeting at χ, take the countably infinite members of the union of
the power sets of proper initial segments. For the size of (χ⁺)^ω,
transport sequences to the power set of χ and code their graphs.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w ν χ μ F : M.Domain}

theoremₛ gch_successor_power (hg : GCH_d I) (hw : M.IsOmega w)
    (inf : M.IsInfiniteCardinal I w χ) (next : M.IsHartogsNumber I μ χ)
    (space : M.IsFunctionSpace I F w μ) : M.Equinumerous I F μ := by
  obtainₛ P, pow := ⟪𝒫(χ)⟫ via Z
  have eq := hg w χ P μ hw inf pow next
  obtain_dep ⟨G,seq⟩ := ZF.exists_functionSpace Z I w P
  have upper := ZF.power_function_bound_l I Z hw inf inf.2 pow seq
  have fg := transport_sequences C space seq (equi_le C (eq.symm Z I))
  obtain_dep ⟨z,_,zw⟩ := hw.1.1
  exact ZF.equinumerous_of_cardinalLessOrEqual Z I
    (transLE C fg (transLE C upper (equi_le C eq)))
    (ZF.exists_constantFunctionInjection Z I space ⟨z,zw⟩)

theoremₛ gch_ladder_arithmetic (hg : GCH_d I) (hw : M.IsOmega w)
    (wc : M.mem w χ) (cc : M.IsCardinal I χ) (next : M.IsHartogsNumber I μ χ)
    (one : M.IsHartogsNumber I ν w) :
    SmallContinuum I w μ ∧ CountablePowers I w ν μ := by
  have wi : M.IsInfiniteCardinal I w w :=
    ⟨ZF.omega_cardinal_l I Z hw,subset_le C (fun _ m => m)⟩
  have ci : M.IsInfiniteCardinal I w χ := ⟨cc,subset_le C (cc.1.transitive w wc)⟩
  have vm := (next.2 ν one.1).mpr (subset_le C (one_le C wc cc one))
  obtainₛ P, pow := ⟪𝒫(w)⟫ via Z
  obtain_dep ⟨F,f⟩ := ZF.exists_functionSpace Z I w μ
  obtain_dep ⟨G,g⟩ := ZF.exists_functionSpace Z I w ν
  exact ⟨⟨P,pow,ν,vm,equi_le C (hg w w P ν hw wi pow one)⟩,
    F,G,f,g,gch_successor_power C hg hw ci next f,
    ν,vm,equi_le C (gch_successor_power C hg hw wi one g)⟩

theoremₛ gch_bounded_power (hg : GCH_d I) (hw : M.IsOmega w)
    (cc : M.IsUncountableCardinal I w χ) {a P : M.Domain}
    (ac : M.mem a χ) (pow : M.IsPowerSetOf P a) : M.CardinalLessOrEqual I P χ := by
  obtain_dep ⟨ρ,rc,ri,⟨_,inj⟩,_⟩ := ZF.common_cardinal_l I Z cc.1.1 cc.2 ac ac
  obtain_dep ⟨Q,t,_,power,next,bij⟩ := ZF.gch_power_l I Z hg hw ri
  have tc : M.MemberSubset t χ := by
    rcases KP.ordinal_trichotomy_l k next.1 cc.1.1 with e | m | m
    · exact e ▸ fun _ h => h
    · exact cc.1.1.transitive t m
    exact (ZF.cardinal_not_le_member_l I Z cc.1 rc ((next.2 _ cc.1.1).mp m)).elim
  exact transLE C (ZF.power_injection_l I Z pow power inj)
    (transLE C ⟨_,bij.1⟩ (subset_le C tc))

set_predicate InitialPower / initialPower_m (a P) in M :=
  ⟪Formula.satisfies_isPowerSet_iff(P,a)⟫

theoremₛ gch_meeting (hg : GCH_d I) : MeetingLaw I := by
  intro w θ χ hw one cc
  have inf : M.IsInfiniteCardinal I w χ := ⟨cc.1,subset_le C (cc.1.1.transitive w cc.2)⟩
  let φ : BinarySchema 0 := ⟨closedₛ initialPower_m (.bound 1) .newest⟩
  let env : Env M 0 := ⟨Fin.elim0,fun _ => w⟩
  have read a P : φ.denote env a P ↔ InitialPower a P := readₛ initialPower_sat_l ..
  obtain_dep ⟨H,hc,src,pick⟩ := choose_range C φ env read cc.1.1 (X := χ)
    (subset_le C (fun _ m => m)) (by
      intro a _
      obtainₛ P, pow := ⟪𝒫(a)⟫ via Z
      exact ⟨P,pow⟩)
  obtainₛ U, un := ⟪⋃H⟫ via Z
  have size := ZFC.infinite_union_l I C hw inf hc un (by
    intro P ph
    obtain_dep ⟨a,ac,pow⟩ := src P ph
    exact gch_bounded_power C hg hw cc ac pow)
  obtainₛ Q, cut := ⟪B ∈ U | Counted(w,χ,B)⟫ via Z using I
  have qu : M.MemberSubset Q U := fun B m => ((cut B).mp m).1
  refine ⟨Q,transLE C (subset_le C qu) size,fun B m => ((cut B).mp m).2,?_⟩
  intro X xc eq
  have large : ¬ M.CardinalLessOrEqual I X w := fun xw =>
    KP.mem_irrefl_d k θ ((one.2 θ one.1).mpr (transLE C (equi_le C (eq.symm Z I)) xw))
  obtain_dep ⟨a,ax,B,bx,ba,bw⟩ := first_piece C cc.1.1 (hw.isOrdinal k) xc large
  obtain_dep ⟨P,ph,pow⟩ := pick a (xc a ax)
  have bu := (un B).mpr ⟨P,ph,(pow B).mpr ba⟩
  exact ⟨B,(cut B).mpr ⟨bu,fun x m => xc x (bx x m),bw⟩,B,fun x =>
    ⟨fun h => ⟨h,bx x h⟩,fun h => h.1⟩,bw⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
