import MatrixSources

/-! All restrictions of a schedule of checked σ-linked iterands. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

theoremₛ subplan (ps : Plan_d M S) (sub : M.MemberSubset U S) : Plan_d M U := by
  refine ⟨fun _ h => ps.1 _ (sub _ h),?_⟩
  rintro i x y ⟨v,key,hv⟩ ⟨u,tag,hu⟩
  exact ps.2 i x y ⟨v,key,sub _ hv⟩ ⟨u,tag,sub _ hu⟩

theoremₛ powers (hw : M.IsOmega w) (empty : ∀ x, ¬ M.mem x b) (hd : ord δ)
    (plan : Plan_d M S) (power : M.IsPowerSetOf X S) : ∃ L, Grid_d pairs w b δ X L :=
  grid Z hw empty hd fun _ h => subplan plan ((power _).mp h)

include Z in
/-- The three checks are shared even at prefixes whose first
coordinates differ. -/
theoremₛ checked (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (pre : Preord_d M P Q) (top : Top_d (M := M) P Q r)
    (link : Linked_d pairs w P Q) (ca : Check_d M b P A) (ct : Check_d M b Q T)
    (cy : Check_d M b r t) (row : Row_stage_d M i B R b) :
    Named_d M B R b A T t ∧ Forces_d M B R B colorBody (ord_env_l M A T) b := by
  have na := check_name_l M (check_range_l M zf) row.base ca
  have nt := check_name_l M (check_range_l M zf) row.base ct
  have ny := check_name_l M (check_range_l M zf) row.base cy
  constructor
  · apply named_of_read Z enum onto row.order row.base na nt ny
    intro G gen gb a s y va vs vy
    obtain_dep ⟨e,chk,full,inj⟩ := check_map_l row.order zf gen gb
    have ez := preserves_zfc_l row.order Z gen
    rw [qval_unique_l va (chk _ _ ca),qval_unique_l vs (chk _ _ ct),qval_unique_l vy (chk _ _ cy)]
    exact ⟨image_preord Z ez e inj full pre,image_top Z ez e inj full top⟩
  apply color_of_read Z enum onto row.order row.base na nt
  intro G gen gb a s va vs
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l row.order zf gen gb
  have ez := preserves_zfc_l row.order Z gen
  have nat := image_omega_l (hEN := ez.1) e inj full zf
    (internal_foundation_l row.order zf gen) hw
    (fun Y => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) Y (e w))
  rw [qval_unique_l va (chk _ _ ca),qval_unique_l vs (chk _ _ ct)]
  exact ⟨e w,nat,image_linked Z ez e inj full link⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Ground_d / ground_m (w b S) in M using I :=
  ⟪∀ i A T t, Pick_d(S,i,A,T,t) → ∃ P Q r, check_sat_l(b,P,A) ∧ check_sat_l(b,Q,T) ∧
    check_sat_l(b,r,t) ∧ preord_sat_l(P,Q) ∧ top_sat_l(P,Q,r) ∧ Linked_d(w,P,Q)⟫

/-- For an arbitrary schedule of checked σ-linked posets the
powerset of the schedule forms an internally indexed matrix.
Every specified coordinate is executed on every row containing it. -/
theoremₛ ground_grid (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (empty : ∀ x, ¬ M.mem x b) (hd : ord δ)
    (ps : Plan_d M S) (ground : Ground_d pairs w b S) (power : M.IsPowerSetOf X S) :
    ∃ L, Grid_d pairs w b δ X L ∧ Executed_d pairs w b δ L := by
  obtain_dep ⟨L,mat⟩ := powers Z hw empty hd ps power
  refine ⟨L,mat,executed Z hw mat ?_⟩
  intro U hu i j hj succ A T t pick
  obtain_dep ⟨P,Q,r,ca,ct,cy,pre,top,link⟩ := ground i A T t (pick_mono ((power U).mp hu) pick)
  obtain_dep ⟨F,G,c⟩ := (mat.2.1 U hu).2
  have sys := ((mat.2.2.1 U F G).mp c).2.1
  have hi := hd.transitive j hj i succ.predecessor_mem
  obtain_dep ⟨B,hb⟩ := (sys.conditions.2.2 i).mp hi
  obtain_dep ⟨R,hr⟩ := (sys.relations.2.2 i).mp hi
  exact ⟨U,F,G,B,R,c,fun _ h => h,hb,hr,
    checked Z enum onto hw pre top link ca ct cy (sys.stages i B R hb hr)⟩

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate GroundLaw_d / groundLaw_m () in M using I, hE :=
  ⟪∀ w b δ S X, Formula.satisfies_isOmega_iff(w) → (∀ x, ¬ x ∈ b) →
    Formula.satisfies_isOrdinal_iff(δ) → Plan_d(S) → Ground_d(w,b,S) →
    Formula.satisfies_isPowerSet_iff(X,S) → ∃ L, Grid_d(w,b,δ,X,L) ∧ Executed_d(w,b,δ,L)⟫

noncomputable def groundLaw : Sentence := ⟨groundLaw_m,groundLaw_m_freeClosed⟩

theoremₛ derives_ground : Derives ZFC groundLaw := by
  apply Values.derive_on_countable_grounds
  intro N C enum onto η
  let I := kpair_interpretation_l N C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))
  exact (groundLaw_sat_l I C.1 η).mpr fun _ _ _ _ _ => ground_grid C enum onto

end Matrix
end InfinitaryCombinatorics.CountableSupport
