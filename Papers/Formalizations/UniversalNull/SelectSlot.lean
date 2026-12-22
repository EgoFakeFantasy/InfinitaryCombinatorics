import Formalizations.UniversalNull.ClopenAway
import Formalizations.UniversalNull.SideJoin

/-! Select one cell from a positive finite union by induction on an internally finite family. No countable additivity of the state is used. -/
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
open Forest Insertion Samples Samples.Pricing Samples.Disintegration Birth BooleanZF
variable {Γ Ψ Φ : M.Domain}
open RandomInput Prefix Support Compression
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
variable (od : Cond_order_d M E₀ T₀ E₀) (hc : M.mem c₀ E₀)
    (top : ∀ p, M.mem p E₀ → ent p c₀ T₀)
    (nt : NamedCharge_d M w E₀ T₀ c₀ D V z t₀)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate SlotSelection_d / slotSelection_m (E T c t D V X Ψ G) in M using I₀ :=
  ⟪∀ U a, Formula.satisfies_isUnion_iff(U,G) → (∃ i, i ∈ G) → entry_sat_l(U,a,Ψ) →
    canMeet_sat_l(E,T,c,t,D,V,X,a) → ∃ Y ∈ G, ∃ y, entry_sat_l(Y,y,Ψ) ∧ canMeet_sat_l(E,T,c,t,D,V,X,y)⟫

include hw py onto stage part od hc top nt in
theoremₛ select_slot (hx : M.mem X D) (fg : fin G)
    (cl : ∀ Y, M.mem Y G → Clopen_d M w P Y) :
    SlotSelection_d pairs E₀ T₀ c₀ t₀ D V X Ψ G := by
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_,_,cm,_⟩ := st
  obtainₛ Q,powG := ⟪𝒫(G)⟫
  obtainₛ Y,read := ⟪S ∈ Q | slotSelection_sat_l(E₀,T₀,c₀,t₀,D,V,X,Ψ,S)⟫ using pairs
  refine finite_requirements Z hw fg powG read ?_ ?_
  · rintro H empty _ _ _ ⟨x,hx⟩
    exact (empty _ hx).elim
  intro H i L sub hi ih ins U a un _ ua paid
  obtainₛ W,uw := ⟪⋃H⟫
  have both x : M.mem x U ↔ M.mem x i ∨ M.mem x W := by
    rw [un x,uw x]
    constructor
    · rintro ⟨A,hA,xa⟩
      rcases (ins _).mp hA with h|rfl
      · exact .inr ⟨A,h,xa⟩
      exact .inl xa
    rintro (xi|⟨A,hA,xa⟩)
    · exact ⟨i,(ins _).mpr (.inr rfl),xi⟩
    exact ⟨A,(ins _).mpr (.inl hA),xa⟩
  have il := (ins i).mpr (.inr rfl)
  by_cases nonempty : ∃ x, M.mem x H
  · have cw := clopen_finite_union Z hw (ZF.finite_subset_l pairs zf fg sub)
      (fun _ h => cl _ (sub _ h)) uw
    obtain_dep ⟨x,_,ix⟩ := cm.1 _ (cl _ hi)
    obtain_dep ⟨y,_,wy⟩ := cm.1 _ cw
    rcases split_hit Z hw enum onto od hc top ba nt hx (cm.2 _ _ ua).2.1 (cm.2 _ _ ix).2.1
      (cm.2 _ _ wy).2.1 (fun _ _ => clopen_away Z hw py enum onto stage part ua ix wy
        (fun v vu no => ((both v).mp vu).resolve_left no)) paid with left | right
    · exact ⟨i,il,x,ix,left⟩
    obtain_dep ⟨v,hv,ok⟩ := ih W y uw nonempty wy right
    exact ⟨v,(ins _).mpr (.inl hv),ok⟩
  have eq := Z.1.eq_of_same_members U i fun x => (both x).trans
    ⟨fun h => h.elim id (fun h' => ((uw x).mp h').elim fun y h => (nonempty ⟨y,h.1⟩).elim),Or.inl⟩
  exact ⟨i,il,a,eq ▸ ua,paid⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
