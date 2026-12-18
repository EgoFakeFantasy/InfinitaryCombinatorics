import MatrixIterand

/-! Old names at a larger row, including the forced preorder and top. -/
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

include Z in
theoremₛ lift_names (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (lo : Row_stage_d M i B R b) (hi : Row_stage_d M i D V b)
    (sub : Complete_d M B R D V) (h : Named_d M B R b A T t) : Named_d M D V b A T t := by
  apply named_of_read Z enum onto hi.order hi.base (incl_name sub.1 h.1)
    (incl_name sub.1 h.2.1) (incl_name sub.1 h.2.2.1)
  intro G gen gb a s y va vs vy
  obtain_dep ⟨ι,inc⟩ := model Z lo.order hi.order sub gen
  let F := fun q => M.mem q B ∧ G q
  obtain_dep ⟨x,vx⟩ := name_value_l (R := R) (z := B) (U := F) h.1
  obtain_dep ⟨u,vu⟩ := name_value_l (R := R) (z := B) (U := F) h.2.1
  obtain_dep ⟨v,vv⟩ := name_value_l (R := R) (z := B) (U := F) h.2.2.1
  have known := read_named Z lo.order inc.generic ⟨lo.base,gb⟩ h vx vu vv
  have ez := preserves_zfc_l hi.order Z gen
  rw [qval_unique_l va (inc.names _ _ vx),qval_unique_l vs (inc.names _ _ vu),
      qval_unique_l vy (inc.names _ _ vv)]
  exact ⟨image_preord inc.zfc ez ι inc.injective inc.full known.1,
    image_top inc.zfc ez ι inc.injective inc.full known.2⟩

variable (M : Structure.{u}) (ψ : UnarySchema 4) in
set_predicate Lift_d / lift_m () in M using ψ :=
  ⟪∀ i B R D V b A T t, row_stage_sat_l(i,B,R,b) → row_stage_sat_l(i,D,V,b) →
    Complete_d(B,R,D,V) → Named_d(B,R,b,A,T,t) →
    Named_d(D,V,b,A,T,t) ∧ RelTest_d(B,D,V,A,T,A,T)⟫

noncomputable def liftIterand : Sentence := ⟨lift_m probe,lift_m_freeClosed probe⟩

/-- An old iterand can be used with the same three names at
any larger row. This does not presume upward absoluteness of ccc. -/
theoremₛ derives_lift : Derives ZFC liftIterand := by
  apply Values.derive_on_countable_grounds
  intro N C enum onto η
  apply (lift_sat_l N probe C.1 η).mpr
  intro i B R D V b A T t lo hi sub h
  exact ⟨lift_names C enum onto lo hi sub h,
    shared C enum onto lo hi sub h.1 h.2.1 h.2.2.2.1⟩

include Z in
theoremₛ lift (lo : Row_stage_d M i B R b) (hi : Row_stage_d M i D V b)
    (sub : Complete_d M B R D V) (h : Named_d M B R b A T t) :
    Named_d M D V b A T t ∧ Extends_d M B D V A T A T := by
  have sat := FirstOrderSemantics.sound_l Z derives_lift
  rw [Structure.satisfiesSentence_iff] at sat
  exact (lift_sat_l M probe Z.1 (Definable.nilEnv b)).mp (sat (fun _ => b))
    i B R D V b A T t lo hi sub h

include Z in
theoremₛ same_step (lo : Row_stage_d M i B R b) (hi : Row_stage_d M i D V b)
    (sub : Complete_d M B R D V) (h : Named_d M B R b A T t)
    (smallNext : Row_next_d M i B R b A T t E I)
    (largeNext : Row_next_d M i D V b A T t X Y) : Adjacent_d M probe i b B R D V E I X Y := by
  obtain_dep ⟨W,C,J,lpool,left,lrepr⟩ := smallNext
  obtain_dep ⟨U,C',J',rpool,right,rrepr⟩ := largeNext
  obtain ⟨k,ext⟩ := lift Z lo hi sub h
  exact .inr ⟨A,T,A,T,t,W,U,⟨h.2.1,h.2.2.2.1,C,J,left,lrepr⟩,
    ⟨k.2.1,k.2.2.2.1,C',J',right,rrepr⟩,pool_mono Z sub.1 lpool rpool,ext⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
