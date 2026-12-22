import Formalizations.UniversalNull.PreparationReading

/-! The choice of one reading stage per index is an internal graph.
It is fixed before any generic filter is used. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
variable {Ω : M.Domain → Prop}
variable (prep : Prepared pairs w a B R D S) (gen : Generic_d M B R B Ω)
local_alias "target" => extension_l M (ZFC.models_zf_l Z) B R B Ω
local_alias "loc" => extension_l M (ZFC.models_zf_l Z) e V e (fun p => M.mem p e ∧ Ω p)
variable (gb : Ω b) (ι : M.Domain → (target).Domain)
variable (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
variable (full : ∀ x y, (target).mem y (ι x) ↔ ∃ i, M.mem i x ∧ ι i = y)
variable (inj : Function.Injective ι)
local_alias "ez" => preserves_zfc_l prep.sys.order Z gen

section
variable (M : Structure.{u})
set_predicate RowBit_d / rowBit_m (H i n p) in M :=
  ⟪∃ x, kpair_sat_l(x,i,n) ∧ entry_sat_l(x,p,H)⟫

set_predicate ReadsIndex_d / readsIndex_m (w B R H d i) in M :=
  ⟪∃ T, (∀ n ∈ w, ∀ p ∈ B, entry_sat_l(n,p,T) ↔ RowBit_d(H,i,n,p)) ∧
    capture_sat_l(B,R,B,w,T,d)⟫

set_predicate SelectIndex_d / selectIndex_m (e i d S H R B w) bound in M :=
  ⟪entry_sat_l(e,d,S) ∧ ReadsIndex_d(w,B,R,H,e,i)⟫
end

include prep in
theoremₛ matrix_capture (hd : M.mem d D) (H c : M.Domain) :
    ∃ f, fn f c D ∧ ∀ i e, ent i e f → ent e d S ∧ ReadsIndex_d M w B R H e i := by
  let ρ := ((((((Definable.nilEnv B).push w).push B).push R).push H).push S).push d
  let φ : BinarySchema 6 := {code := closedₛ[selectIndex_m_freeClosed] selectIndex_m}
  have read i e : φ.denote ρ i e ↔ SelectIndex_d M e i d S H R B w :=
    readₛ selectIndex_sat_l M Z.1 ((ρ.push i).push e)
  obtain_dep ⟨h,strat⟩ := prep.play d hd
  obtainₛ L,un := ⟪w ∪ B⟫
  obtain_dep ⟨f,ff,sel⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := c) (Y := D) (by
    intro i _
    obtainₛ T,graph,rule := ⟪n,p ∈ L | rowBit_sat_l(H,i,n,p)⟫ using pairs
    obtain_dep ⟨e,he,ed,cap⟩ := capture Z prep.omega prep.inf prep.unc prep.sys prep.ccc
      strat prep.inf.2 T
    refine ⟨e,he,(read _ _).mpr ⟨ed,T,?_,cap⟩⟩
    intro n hn p hp
    exact (rule n p).trans ((and_iff_right ((un _).mpr (.inl hn))).trans
      (and_iff_right ((un _).mpr (.inr hp)))))
  exact ⟨f,ff,fun i e ie => (read i e).mp (sel _ _ ie)⟩

include prep gen in
theoremₛ index_read (he : M.mem e D) (hit : ∃ b, M.mem b e ∧ Ω b)
    (read : ReadsIndex_d M w B R H e i) (hn : M.mem n w)
    (lower : Lower_d M B R B (fun p => RowBit_d M H i n p)) :
    (∃ p, Ω p ∧ RowBit_d M H i n p) ↔ ∃ p, (M.mem p e ∧ Ω p) ∧ RowBit_d M H i n p := by
  refine ⟨?_,fun ⟨p,hp,yes⟩ => ⟨p,hp.2,yes⟩⟩
  rintro ⟨q,gq,yes⟩
  obtain_dep ⟨T,tr,cap⟩ := read
  have down : Lower_d M B R B (fun p => ent n p T) := fun p r hp rp h =>
    (tr n hn r rp.1).mpr (lower p r hp rp ((tr n hn p hp).mp h))
  obtain_dep ⟨p,hp,np⟩ := (read_row Z prep.sys gen he hit cap hn down).mp
    ⟨q,gq,(tr _ hn _ (gen.proper _ gq).1).mpr yes⟩
  exact ⟨p,hp,(tr _ hn _ (gen.proper _ hp.2).1).mp np⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
