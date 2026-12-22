import Formalizations.UniversalNull.RelativePacking

/-! Pigeonholing at a fixed level of the clopen approximation.
The output is a bound for an open error after deleting the prefix. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Spill_d / spill_m (X a n m U P w) bound in M using I₀ :=
  ⟪CantorMass.clopen_sat_l(w,P,X) ∧ X ⊆ U ∧
    (∀ x ∈ X, CantorMass.agree_sat_l(n,a,x)) ∧ ¬ CantorMass.tiny_sat_l(w,m,X)⟫

theoremₛ spill_separation (aa : M.MemberSubset a n) (bb : M.MemberSubset b n)
    (left : Spill_d pairs X a n m U P w) (right : Spill_d pairs Y b n m U P w)
    (hx : M.mem x X) (hy : M.mem x Y) : a = b := by
  have eq := link (left.2.2.1 x hx) (flip (right.2.2.1 x hy))
  exact Z.1.eq_of_same_members a b fun i =>
    ⟨fun hi => (eq i (aa i hi)).mp hi,fun hi => (eq i (bb i hi)).mpr hi⟩

theoremₛ good_word (hw : M.IsOmega w) (py : pow P w)
    (hn : M.mem n w) (hk : M.mem k w) (hr : M.mem r w)
    (nr : plus m n r) (kr : plus l k r) (light : Light_d pairs w P l U)
    (dec : Decided_d M P C n) (big : ¬ Tiny_d pairs w k C) :
    ∃ a, M.mem a C ∧ M.MemberSubset a n ∧ ∀ X, ¬ Spill_d pairs X a n m U P w := by
  obtain_dep ⟨A,wa⟩ := words Z n C
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ W,pw := ⟪𝒫(n)⟫
  obtainₛ K,pk := ⟪𝒫(k)⟫
  obtainₛ D,pd := ⟪𝒫(m)⟫
  obtainₛ E,pe := ⟪𝒫(l)⟫
  have aw : M.MemberSubset A W := fun a ha => (pw a).mpr ((wa a).mp ha).2
  have fa := ZF.finite_subset_l pairs zf (small_words Z hw hn pw) aw
  have fe := small_words Z hw (ZF.ordinalAddition_mem_omega zf pairs hw hk hr kr) pe
  let ρ := (((((Definable.nilEnv w).push w).push P).push U).push m).push n
  let φ : BinarySchema 5 := {code := closedₛ[spill_m_freeClosed] spill_m}
  have read a X : φ.denote ρ a X ↔ Spill_d pairs X a n m U P w :=
    readₛ spill_sat_l pairs Z.1 ((ρ.push a).push X)
  apply Classical.byContradiction
  intro bad
  obtain_dep ⟨f,ff,choice⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := A) (Y := Q) (by
    intro a ha
    obtain ⟨ac,an⟩ := (wa a).mp ha
    apply Classical.byContradiction
    intro no
    exact bad ⟨a,ac,an,fun X spill => no ⟨X,(pq X).mpr spill.1.1,(read a X).mpr spill⟩⟩)
  have rule a X (ax : ent a X f) := (read a X).mp (choice a X ax)
  obtainₛ B,ran := ⟪ranₛ(f)⟫
  have onto X (hx : M.mem X B) := (ran X).mp hx
  have send : M.IsSetFunctionFromTo pairs f A B := by
    refine ⟨ff.1,ff.2.1,?_⟩
    intro i hi
    obtain_dep ⟨X,_,ix⟩ := ff.2.2 i hi
    exact ⟨X,(ran X).mpr ⟨i,ix⟩,ix⟩
  have fb := ZF.finite_image_l pairs zf hw fa send (by
    intro X hx
    obtain_dep ⟨i,ix⟩ := onto X hx
    exact ⟨i,ff.input_mem_of_pairMember ix,ix⟩)
  have sub {i X} (ix : ent i X f) := ((wa i).mp (ff.input_mem_of_pairMember ix)).2
  have sep {i j X Y x} (ix : ent i X f) (jy : ent j Y f) (hx : M.mem x X) (hy : M.mem x Y) :=
    spill_separation Z (sub ix) (sub jy) (rule i X ix) (rule j Y jy) hx hy
  have ab : card A B := by
    refine ⟨f,send,?_⟩
    intro i j X ix jx
    apply Classical.byContradiction
    intro ne
    exact (rule i X ix).2.2.2 (tiny_empty Z hw m (fun x h => ne (sep ix jx h h)))
  have cl X (hx : M.mem X B) := (onto X hx).elim fun a ax => (rule a X ax).1
  obtainₛ T,un := ⟪⋃B⟫
  have sm : Cost_d pairs w E T := by
    refine cost_at Z (light T (clopen_finite_union Z hw fb cl un) ?_) pe
    intro x h
    obtain_dep ⟨X,hx,xx⟩ := (un x).mp h
    obtain_dep ⟨a,ax⟩ := onto X hx
    exact (rule a X ax).2.1 x xx
  have le : CantorMass.Upper_d pairs E B D := by
    refine relative_packing Z hw py fb fe cl ?_ ?_ un sm
    · intro X Y x hx hy xx xy
      obtain_dep ⟨i,ix⟩ := onto X hx
      obtain_dep ⟨j,jy⟩ := onto Y hy
      exact ff.1.2 i X Y ix ((sep ix jy xx xy).symm ▸ jy)
    intro X hx cost
    obtain_dep ⟨a,ax⟩ := onto X hx
    exact (rule a X ax).2.2.2 ⟨D,pd,cost⟩
  have kb := cancel_precision Z hw py hn hk hr nr kr pd pe pw pk fb le
  exact big ⟨K,pk,start Z hw py hn dec pw wa
    (weaker Z kb (CantorMass.refl Z K) ab)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
