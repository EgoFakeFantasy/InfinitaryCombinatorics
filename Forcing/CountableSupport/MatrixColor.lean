import MatrixLinked

/-! Reading a linked colouring once and reusing it above its source. -/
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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate HasColor_d / hasColor_m (A T) in M using I :=
  ⟪∃ m, Formula.satisfies_isOmega_iff(m) ∧ Linked_d(m,A,T)⟫

noncomputable def colorBody : Formula 1 2 := hasColor_m .newest (.bound 1)
theorem colorClosed : colorBody.FreeClosed := hasColor_m_freeClosed _ _ rfl rfl

variable (M : Structure.{u}) in
attribute [local simp] colorClosed in
set_predicate ColorCheck_d / colorCheck_m (B R b A T) in M
    using (2 : Nat), colorBody, colorClosed satisfies colorCheck_read_l :=
  ⟪force_at_anchor_sat_l(rowₛ[A,T],B,R,B,b,T)⟫

theoremₛ colorCheck_sat_l (M : Structure.{u}) (hE : Extensional M) {n}
    (ρ : Env M n) (B R b A T : Term n) :
    Formula.satisfies ρ (colorCheck_m B R b A T) ↔
      Forces_d M (B.eval ρ) (R.eval ρ) (B.eval ρ) colorBody
        (ord_env_l M (A.eval ρ) (T.eval ρ)) (b.eval ρ) := by
  simp only [colorCheck_read_l M hE,ColorCheck_d]
  apply forces_env_l hE colorBody colorClosed
  exact Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))

theoremₛ color_of_read (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (O : order B R B) (hb : M.mem b B) (na : Name_d M B A) (nt : Name_d M B T)
    (read : ∀ G, ∀ g : Generic_d M B R B G, G b → ∀ a s : (extension_l M zf B R B G).Domain,
      Qval_d M B R B G A a → Qval_d M B R B G T s →
      let L := extension_l M zf B R B G
      let z := preserves_zfc_l O Z g
      ∃ m, L.IsOmega m ∧ Linked_d
        (kpair_interpretation_l L z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))) m a s) :
    Forces_d M B R B colorBody (ord_env_l M A T) b := by
  have ok : ∀ v : Term 2, Name_d M B (v.eval (ord_env_l M A T)) := by
    intro v
    cases v with
    | free _ => exact nt
    | bound j => exact Fin.cases na (fun _ => nt) j
  apply test_regular Z enum onto O (forces_regular_l O zf colorBody _ ok) hb
  intro G gen gb
  let L := extension_l M zf B R B G
  have z := preserves_zfc_l O Z gen
  let I := kpair_interpretation_l L z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  obtain_dep ⟨a,va⟩ := name_value_l (R := R) (z := B) (U := G) na
  obtain_dep ⟨s,vs⟩ := name_value_l (R := R) (z := B) (U := G) nt
  exact (forcing_closed_truth_l zf O gen colorBody colorClosed (ord_env_l M A T)
    (ord_env_l L a s) (Fin.cases va (Fin.cases vs (fun j => Fin.elim0 j)))).mpr
    ((hasColor_sat_l I z.1 (ord_env_l L a s) .newest (.bound 1)).mpr (read G gen gb a s va vs))

include Z in
/-- A σ-linked iterand from a source row remains ccc over the
larger prefix. The antichain can be new there. The old colouring
works on the entire image of the poset. -/
theoremₛ lift_ccc (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (lo : Row_stage_d M i B R b) (hi : Row_stage_d M i D V b)
    (sub : Complete_d M B R D V) (h : Named_d M B R b A T t)
    (color : Forces_d M B R B colorBody (ord_env_l M A T) b) :
    Forces_d M D V D chainBody (ord_env_l M A T) b := by
  apply ccc_of_read Z enum onto hi.order hi.base (incl_name sub.1 h.1) (incl_name sub.1 h.2.1)
  intro G gen gb a s va vs
  obtain_dep ⟨ι,inc⟩ := model Z lo.order hi.order sub gen
  let F := fun q => M.mem q B ∧ G q
  let L := extension_l M zf B R B F
  have z := ZFC.models_zf_l inc.zfc
  let I := kpair_interpretation_l L inc.zfc.1 (KP.exists_pair (ZF.modelsKP z))
  obtain_dep ⟨x,vx⟩ := name_value_l (R := R) (z := B) (U := F) h.1
  obtain_dep ⟨u,vu⟩ := name_value_l (R := R) (z := B) (U := F) h.2.1
  have known := (forcing_closed_truth_l zf lo.order inc.generic colorBody colorClosed
    (ord_env_l M A T) (ord_env_l L x u)
    (Fin.cases vx (Fin.cases vu (fun j => Fin.elim0 j)))).mp ⟨b,⟨lo.base,gb⟩,color⟩
  obtain_dep ⟨m,hm,link⟩ := (hasColor_sat_l I inc.zfc.1 (ord_env_l L x u) .newest (.bound 1)).mp known
  have ez := preserves_zfc_l hi.order Z gen
  have nat := image_omega_l (hEN := ez.1) ι inc.injective inc.full z
    (internal_foundation_l hi.order zf gen) hm
    (fun Y => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) Y (ι m))
  rw [qval_unique_l va (inc.names _ _ vx),qval_unique_l vs (inc.names _ _ vu)]
  exact ⟨ι m,nat,linked_ccc ez (image_linked inc.zfc ez ι inc.injective inc.full link)⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
