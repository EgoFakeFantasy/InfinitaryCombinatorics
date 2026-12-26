import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Size
import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Displace

/-! # One threshold for a small family of parameters

Choose an internal shift threshold for each element and bound the range by
regularity. Neither the family nor its enumeration has to lie in the iterate.
对小族的每个元素选内部位移阈值，由正则性统一界定，不要求整个族属于迭代层。
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {P L g n o m : M.Domain}
variable {G' H' F' R' X' N' U' T' L' c' f h u v : M.Domain}

variable {S O Z' Q R₀ i' J : M.Domain}

variable {ν : M.Domain}

variable {X₀ U₀ : M.Domain}

variable (l : M.Models KP) in
set_predicate EventuallyFixed / eventuallyFixed_m (μ T V B N x c) in M using l,l.1,(kp_pair_l l) :=
  ⟪∀ i j f g, c ∈ i → Ot_shift_d(μ,i,j,f) →
    Dj_seed_shift_d(μ,T,V,B,N,f,g) → rd_entry0_sat_l(x,x,g)⟫

variable (hw : M.IsOmega w) (reg : M.IsRegularCardinal I μ)
    (run : Dj_high_run_m k d X₀ U₀ μ T V) (ux : M.MemberSubset U₀ X₀)
    (ran : M.IsRangeOf I B run.f)
include C hw reg run ux ran

theoremₛ simultaneous_threshold (cm : M.mem χ μ)
    (small : M.CardinalLessOrEqual I U χ) (ut : M.MemberSubset U T) :
    ∃ c, M.mem c μ ∧ ∀ ⦃i j f g⦄, M.mem c i → Ot_shift_d I μ i j f →
      Dj_seed_shift_d k μ T V B run.N f g → ∀ x, M.mem x U → Rd_entry_d x x g := by
  let φ : BinarySchema 5 := ⟨closedₛ set! (c x μ T V B N) ⟪⌜eventuallyFixed_m⌝ₚ(μ,T,V,B,N,x,c)⟫⟩
  let e : Env M 5 := ⟨fun i => [μ,T,V,B,run.N].get i,fun _ => T⟩
  have sat x c : φ.denote e x c ↔ EventuallyFixed k μ T V B run.N x c :=
    readₛ eventuallyFixed_sat_l k ..
  haveₛ⟨q,fn,fixed⟩ := ZFC.uniformize_formula_l I C φ e (X := U) (Y := μ) (by
    intro x xu
    haveₛ⟨c,lc,h⟩ := run.threshold_l Z hw ux ran (ut x xu)
    exact ⟨c,lc,(sat x c).mpr (fun _ _ _ _ ci gap act => h ci gap act)⟩)
  obtainₛ R,r := ⟪ranₛ(q)⟫ via fn
  have sub : M.MemberSubset R μ := fun _ h =>
    ((r _).mp h).elim fun _ xv => fn.output_mem_of_pairMember xv
  have om := reg.isCardinal.1
  have bound := ZF.range_size_l I Z (om.mem cm) small fn r
  haveₛ⟨a,am,le⟩ := (ZF.small_subset_bounded_l I Z reg sub cm bound).exists_bound
  refine ⟨a,am,?_⟩
  intro i j f g ai gap act x xu
  haveₛ⟨c,_,xc⟩ := fn.2.2 x xu
  have oi := (om.mem gap.2.1).mem gap.1
  apply (sat x c).mp (fixed _ _ xc) i j f g _ gap act
  rcases le c ((r c).mpr ⟨x,xc⟩) with eq | ca
  · exact eq.symm ▸ ai
  exact oi.transitive a ai c ca

end InfinitaryCombinatorics.DoddJensen.Guessing
