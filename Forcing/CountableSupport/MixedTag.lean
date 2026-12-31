import MixedSeed
import EDStage

/-! Use the upstream ordered-pair names to pass the same scheduled stock to each restricted factor. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Preliminary
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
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

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
variable {π ℓ ν₀ ν₁ ν₂ ν₃ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ : M.Domain}
open Bookkeeping
local_alias "key" => Matrix.Triple_d M
variable {P₀ R₀ T₀ B₀ A₀ Q₀ F₀ V₀ D₀ G₀ S₀ W₀ U₀ J₀ K₀ X₀ Y₀ L₀ H₀ N₀ E₀ : M.Domain}
variable (M : Structure.{u}) in
set_predicate Tag_d / tag_m (D z l d a) in M :=
  ⟪∃ v, nkpair_sat_l(D,l,d,v) ∧ nkpair_sat_l(D,z,v,a)⟫

include Z in
theoremₛ tag (nz' : Name_d M D z) (nl : Name_d M D l) (nd : Name_d M D d) :
    ∃ a, Name_d M D a ∧ Tag_d M D z l d a := by
  obtain_dep ⟨v,p⟩ := nkpair_l M zf D l d
  obtain_dep ⟨a,q⟩ := nkpair_l M zf D z v
  exact ⟨a,nkpair_name_l M zf nz' (nkpair_name_l M zf nl nd p) q,v,p,q⟩

theoremₛ tag_value (O : order D V D) (gen : Generic_d M D V D Ω)
    (code : Tag_d M D z l d a) {a₀ z₀ l₀ d₀ : (large).Domain}
    (vz : Qval_d M D V D Ω z z₀) (vl : Qval_d M D V D Ω l l₀)
    (vd : Qval_d M D V D Ω d d₀) (va : Qval_d M D V D Ω a a₀) :
    Matrix.Triple_d (large) a₀ z₀ l₀ d₀ := by
  obtain_dep ⟨v,p,q⟩ := code
  obtain_dep ⟨u,vu⟩ := name_value_l (R := V) (z := D) (U := Ω)
    (nkpair_name_l M zf (qval_name_l vl) (qval_name_l vd) p)
  exact ⟨u,nkpair_val_l O zf gen q vz vu va,nkpair_val_l O zf gen p vl vd vu⟩

include Z in
theoremₛ seed (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (row : Row_stage_d M i D V b) (ck : Check_d M b w k) (cl : Check_d M b ξ l)
    (h : Stock_d M D V k l r d) : Eventual.Seed_d M D V k l d := by
  refine ⟨h.2.1,?_⟩
  intro p hp ne
  have name {v s} (c : Check_d M b v s) := check_name_l M (check_range_l M zf) row.base c
  let η₀ : Env M 3 := ⟨Surface.sp_cons d (Surface.sp_cons l
    (Surface.sp_cons k Fin.elim0)),fun _ => D⟩
  apply forces_countable_l row.order zf enum onto (baireRows_m (.bound 2) (.bound 1) .newest)
    (baireRows_m_freeClosed _ _ _ rfl rfl rfl) η₀
    (Fin.cases h.2.1 (Fin.cases (name cl) (Fin.cases (name ck) (fun j => Fin.elim0 j)))) hp ne
  intro U gen _ η val
  have gb := at_top row.order row.base row.top gen
  obtain_dep ⟨e,chk,_,_⟩ := check_map_l row.order zf gen gb
  have ez := preserves_zfc_l row.order Z gen
  obtain_dep ⟨_,vr⟩ := name_value_l (R := V) (z := D) (U := U) h.1
  have ok := read Z ck cl row.order gen gb e chk ez h vr (val 0)
  apply (baireRows_sat_l (pairing ez) ez.1 η (.bound 2) (.bound 1) .newest).mpr
  change BaireRows_d _ (η.bound 2) (η.bound 1) (η.bound 0)
  have ew : η.bound 2 = e w := qval_unique_l (val 2) (chk _ _ ck)
  have el : η.bound 1 = e ξ := qval_unique_l (val 1) (chk _ _ cl)
  rw [ew,el]
  exact ok.1

end Guardrail.Preliminary
end InfinitaryCombinatorics.CountableSupport
