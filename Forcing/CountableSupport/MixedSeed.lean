import BookkeepingLaw
import EDStageLaw
import RestrictedLaw
import RestrictedRandomLaw
import SmallStage
import SmallCohen

/-! Use the maximum principle once to select a name reading every valid section of the scheduled code. -/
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
set_predicate Stock_d / stock_m (D V k l r d) in M :=
  ⟪name_sat_l(D,r) ∧ name_sat_l(D,d) ∧
    force_all_anchor_sat_l[⟨decode_m (.bound 3) (.bound 2) (.bound 1) .newest,
      decode_m_freeClosed _ _ _ _ rfl rfl rfl rfl⟩] (rowₛ[d,r,l,k],D,V,D)⟫

variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (row : Row_stage_d M i D V b) (ck : Check_d M b w k) (cl : Check_d M b ξ l)

include Z enum onto row ck cl in
theoremₛ stock (nr : Name_d M D r) : ∃ d, Stock_d M D V k l r d := by
  let ρ : Env M 3 := (((Definable.nilEnv k).push k).push l).push r
  let φ : UnarySchema 3 := { code := closedₛ decode_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have name {v s} (c : Check_d M b v s) := check_name_l M (check_range_l M zf) row.base c
  have terms : ∀ j, Name_d M D (ρ.bound j) :=
    Fin.cases nr (Fin.cases (name cl) (Fin.cases (name ck) (fun j => Fin.elim0 j)))
  obtain_dep ⟨d,nd,all⟩ := Submatrix.select Z enum onto row.order row.base row.top φ ρ terms (by
    intro U gen η _
    have ez := preserves_zfc_l row.order Z gen
    obtain_dep ⟨S,decoded⟩ := Bookkeeping.decode ez (η.bound 2) (η.bound 1) (η.bound 0)
    have rel : φ.denote η S ↔ Decode_d (pairing ez) (η.bound 2) (η.bound 1) (η.bound 0) S :=
      readₛ decode_sat_l (pairing ez) ez.1 (η.push S) (.bound 3) (.bound 2) (.bound 1) .newest
    exact ⟨S,rel.mpr decoded⟩)
  refine ⟨d,nr,nd,?_⟩
  intro p hp ne
  let η₀ : Env M 4 := ⟨Surface.sp_cons d (Surface.sp_cons r (Surface.sp_cons l
    (Surface.sp_cons k Fin.elim0))),fun _ => D⟩
  apply forces_countable_l row.order zf enum onto φ.code.erase φ.code.closed η₀
    (Fin.cases nd (Fin.cases nr (Fin.cases (name cl) (Fin.cases (name ck)
      (fun j => Fin.elim0 j))))) hp ne
  intro U gen _ η val
  let ξ₀ : Env (extension_l M zf D V D U) 3 :=
    ⟨fun j => η.bound j.succ,η.free⟩
  have h := (UnarySchema.denote_iff φ ξ₀ (η.bound 0)).mp
    (all U gen ξ₀ (Fin.cases (val 1) (Fin.cases (val 2)
      (Fin.cases (val 3) (fun j => Fin.elim0 j)))) _ (val 0))
  have ez := preserves_zfc_l row.order Z gen
  exact (decode_sat_l (pairing ez) ez.1 η (.bound 3) (.bound 2) (.bound 1) .newest).mpr
    ((decode_sat_l (pairing ez) ez.1 (ξ₀.push (η.bound 0))
      (.bound 3) (.bound 2) (.bound 1) .newest).mp h)

include Z ck cl in
theoremₛ read (O : order D V D) (gen : Generic_d M D V D Ω) (gb : Ω b)
    (e : M.Domain → (large).Domain) (chk : ∀ v s, Check_d M b v s → Qval_d M D V D Ω s (e v))
    (ez : (large).Models ZFC) (h : Stock_d M D V k l r d)
    {x₀ d₀ : (large).Domain} (vr : Qval_d M D V D Ω r x₀) (vd : Qval_d M D V D Ω d d₀) :
    Decode_d (pairing ez) (e w) (e ξ) x₀ d₀ := by
  let η : Env (large) 4 := ⟨Surface.sp_cons d₀ (Surface.sp_cons x₀ (Surface.sp_cons (e ξ)
    (Surface.sp_cons (e w) Fin.elim0))),fun _ => d₀⟩
  let ρ : Env M 4 := ⟨Surface.sp_cons d (Surface.sp_cons r (Surface.sp_cons l
    (Surface.sp_cons k Fin.elim0))),fun _ => D⟩
  have sat := (forcing_closed_truth_l zf O gen (decode_m (.bound 3) (.bound 2) (.bound 1) .newest)
    (decode_m_freeClosed _ _ _ _ rfl rfl rfl rfl) ρ η
    (Fin.cases vd (Fin.cases vr (Fin.cases (chk _ _ cl) (Fin.cases (chk _ _ ck)
      (fun j => Fin.elim0 j)))))).mp ⟨b,gb,h.2.2 b (gen.proper b gb).1 (gen.proper b gb).2⟩
  exact (decode_sat_l (pairing ez) ez.1 η (.bound 3) (.bound 2) (.bound 1) .newest).mp sat

end Guardrail.Preliminary
end InfinitaryCombinatorics.CountableSupport
