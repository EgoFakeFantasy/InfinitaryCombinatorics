import BoundCutoff

/-! A single ground table for a proposed new bound on a checked family. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace WeakBounding
open YesMetaZFC.SetTheory.Combinatorics
variable {w X N b B R D V F K H G L p f g k n δ γ α : M.Domain}

variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

variable (M : Structure.{u}) in
private set_predicate TailPair_d / tailPair_m (w f z) in M :=
  ⟪∃ g k, kpair_sat_l(z,g,k) ∧ ∀ i ∈ w, k ∈ i → ∀ x y,
    entry_sat_l(i,x,g) → entry_sat_l(i,y,f) →
    (Formula.satisfies_extensionalEq_iff_eq(x,y) ∨ x ∈ y)⟫

private theoremₛ tail_set {W} (prod : M.IsCartesianProduct pairs W X w) (f : M.Domain) :
    ∃ Y, ∀ g, M.mem g X → ∀ k, M.mem k w → ∀ a, KPair_d M a g k →
      (M.mem a Y ↔ ∀ i, M.mem i w → M.mem k i → ∀ x y, Entry_d M i x g →
        Entry_d M i y f → x = y ∨ M.mem x y) := by
  obtainₛ Y,test := ⟪z ∈ W | tailPair_sat_l(w,f,z)⟫
  refine ⟨Y,fun g hg k hk a pair => ⟨fun ha => ?_,fun bound => (test a).mpr
    ⟨(prod a).mpr ⟨g,hg,k,hk,pair⟩,g,k,pair,bound⟩⟩⟩
  obtain_dep ⟨u,v,uv,h⟩ := ((test a).mp ha).2
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M uv pair
  exact h

/-- Data about the actual generic, with all arguments of the table
in the ground. No assertion that the generic is a ground set. -/
structure Witnesses (M : Structure.{u}) (w X H : M.Domain) (U : M.Domain → Prop) : Prop where
  hit : ∀ g, M.mem g X → ∃ k, M.mem k w ∧ ∃ p, U p ∧ Bounding.Mark_d M H g k p
  bounded : ∀ i, M.mem i w → ∃ a, M.mem a w ∧ ∀ g, M.mem g X →
    ∀ k, M.mem k i → ∀ p, U p → Bounding.Mark_d M H g k p → ∀ v, Entry_d M i v g →
      v = a ∨ M.mem v a

/-- Record the cutoff *together with* each old function. For a given i
one bound works for every certificate whose cutoff is below i. -/
theoremₛ witnesses (hw : M.IsOmega w) (st : Row_stage_d M γ D V b)
    (gen : Generic_d M D V D U) (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (all : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    {t : (later).Domain} (fn : (later).IsSetFunctionFromTo (pairing ez) t (e w) (e w))
    (bound : ∀ g, M.mem g X → LeStar (later) (e w) (e g) t) :
    ∃ H, Witnesses M w X H U := by
  obtainₛ W,prod := ⟪X × w⟫ using pairs
  have square := image_product_l (hEN := ez.1) (hPN := KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
    e inj all prod
  obtain_dep ⟨Y,tail⟩ := tail_set ez square t
  obtain_dep ⟨H,read⟩ := Miller.read_table Z st.order gen st.base e chk W Y
  have mem {x y} : e x ∈ e y ↔ M.mem x y := image_member_l e inj all
  refine ⟨H,?_,?_⟩
  · intro g hg
    obtain_dep ⟨u,hu,test⟩ := bound g hg
    obtain ⟨k,hk,rfl⟩ := (all w u).mp hu
    obtain_dep ⟨a,pr⟩ := (pairs).total g k
    obtain_dep ⟨p,hp,entry⟩ := (read a ((prod a).mpr ⟨g,hg,k,hk,pr⟩)).mp
      ((tail _ (mem.mpr hg) _ (mem.mpr hk) _ (image_kpair_l e all pr)).mpr test)
    exact ⟨k,hk,p,hp,a,pr,entry⟩
  intro i hi
  obtain_dep ⟨u,hu,iu⟩ := fn.2.2 _ (mem.mpr hi)
  obtain ⟨a,ha,rfl⟩ := (all w u).mp hu
  refine ⟨a,ha,?_⟩
  rintro g hg k ki p hp ⟨z,pr,entry⟩ v iv
  have hk := (hw.isOrdinal kp).transitive i hi k ki
  have test := (tail _ (mem.mpr hg) _ (mem.mpr hk) _ (image_kpair_l e all pr)).mp
    ((read z ((prod z).mpr ⟨g,hg,k,hk,pr⟩)).mpr ⟨p,hp,entry⟩)
  exact (test _ (mem.mpr hi) (mem.mpr ki) _ _
    ((image_entry_iff_l e inj all (KP.exists_pair kp) ez.1 _ _ _).mp iv) iu).imp
      (fun eq => inj eq) mem.mp

end WeakBounding


end InfinitaryCombinatorics.CountableSupport
