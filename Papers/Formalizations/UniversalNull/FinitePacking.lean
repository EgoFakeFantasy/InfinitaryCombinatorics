import Formalizations.UniversalNull.PackingInsert
import Formalizations.UniversalNull.TapeChoice

/-! Induction in the object's own natural numbers on a finite nonempty set of distinct keys. Every normalized partition of the bit positions admits the same two density comparisons. -/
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
open Prefix Forest Insertion
open Support
variable (cart : prod X w P) (fam : Family_d pairs w P X F)
variable {Γ Δ Φ Ψ π Γ₁ Γ₂ Δ₁ Δ₂ G₁ G₂ Q₁ Q₂ : M.Domain}
    {f₁ f₂ f₃ g₁ g₂ g₃ h₁ h₂ h₃ : M.Domain}
variable {F₀ B₀ R₀ I₀ J₀ Φ₀ Ψ₀ Γ₀ G₀ : M.Domain}
variable (grp : AutGroup_d M X R F₀) (sub : M.MemberSubset F₀ F)
    (rep : LabelAction_d pairs F₀ Y T G Γ) (alg : BooleanZF.Cba_d pairs Y T o)
open RandomInput BooleanZF
variable {Γ₃ G₃ B₂ R₂ b₂ G₄ Γ₄ S₁ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (base : CompressedBase_d pairs w P F₀ Y L z B R b G Γ)
    (input : KeyInput_d pairs w P F₀ Y L z B R b Γ i D V I J Ψ Φ Γ₁ Q B₀ R₀ b₀ Γ₂)
variable {Y' L' B' R' b' G' Γ' D' V' I' J' Ψ' Φ' Γ₁' Q' B₀' R₀' b₀' Γ₂' H' : M.Domain}
    (base' : CompressedBase_d pairs w P F₀ Y' L' z B' R' b' G' Γ')
    (input' : KeyInput_d pairs w P F₀ Y' L' z B' R' b' Γ' i D' V' I' J' Ψ' Φ' Γ₁' Q' B₀' R₀' b₀' Γ₂')
    (path : InputPath_d pairs D V z Φ Ψ D' V' z Φ' Ψ' Δ g)
variable (grpX : AutGroup_d M X U F₀)
    (sm : PositivePart_d M Q V z B₀ R₀) (sm' : PositivePart_d M Q' V' z B₀' R₀')
open Compression
variable (ff : fn Δ B B') (equ : LabelMap_d M Γ₁ Γ₁' g)
    (inj : ∀ x y t, ent x t g → ent y t g → x = y)
    (rule : ∀ x y, ent x y f ↔ M.mem x B₀ ∧ ent x y g)
variable {Ξ Ξ₁ Ξ₂ Λ Θ Ω : M.Domain}
    (fix : ∀ σ, M.mem σ F₀ → FixesKeys_d M σ) (hi : M.mem i w)
    (next : CompressedBase_d pairs w P F₀ Q V z B₀ R₀ b₀ G₂ Γ₂)
variable {r' ι κ ζ θ θ' ℓ Λ₀ Λ₀' Γ₀' G₀' Θ₁ Λ₁ Ξ' : M.Domain}
variable {Ω₀ Ω₁ Ω₂ Ω₃ κ₀ κ₁ κ₂ κ₃ ρ₀ ρ₁ G₅ Γ₅ : M.Domain}

section
variable (Λ : kpair_convention_l.Interpretation M)
set_predicate PacksKeys_d / packsKeys_m (E w P X U F₀ z B R b Γ) bound in M using Λ :=
  ⟪E ⊆ w → (∃ k, k ∈ E) → ∀ J, keyTapes_sat_l(w,E,J) →
    keyPacking_sat_l(w,P,X,U,F₀,z,B,R,b,Γ,E,J)⟫

set_predicate FinitePacking_d / finitePacking_m () bound in M using Λ :=
  ⟪∀ w P X U F F₀ Y L z B R b G Γ, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    Formula.satisfies_isCartesianProduct_iff(X,w,P) → Prefix.family_sat_l(w,P,X,F) →
    autGroup_sat_l(X,U,F₀) → F₀ ⊆ F → (∀ σ ∈ F₀, fixesKeys_sat_l(σ)) →
    compressedBase_sat_l(w,P,F₀,Y,L,z,B,R,b,G,Γ) →
    ∀ E, finite_sat_l(w,E) → E ⊆ w → (∃ k, k ∈ E) →
      (∃ J, keyTapes_sat_l(w,E,J)) ∧ ∀ J, keyTapes_sat_l(w,E,J) →
        keyPacking_sat_l(w,P,X,U,F₀,z,B,R,b,Γ,E,J)⟫
end

include hw py cart fam sub onto base grpX fix in
theoremₛ packs_keys (small : fin E) : PacksKeys_d pairs E w P X U F₀ z B R b Γ := by
  let ρ := ((((((((((Definable.nilEnv w).push Γ).push b).push R).push B).push z).push F₀).push U).push X).push P).push w
  let φ : UnarySchema 10 := {code := closedₛ[packsKeys_m_freeClosed] packsKeys_m}
  have read S : φ.denote ρ S ↔ PacksKeys_d pairs S w P X U F₀ z B R b Γ :=
    readₛ packsKeys_sat_l pairs Z.1 zf (ρ.push S)
  apply (read E).mp
  refine ZF.finite_ind_l pairs zf hw φ ρ ?_ ?_ E small
  · intro S empty
    apply (read S).mpr
    rintro _ ⟨k,hk⟩
    exact (empty k hk).elim
  intro K i S _ ih add
  apply (read S).mpr
  intro sw live J tapes
  have hi := sw i ((add _).mpr (.inr rfl))
  by_cases had : M.mem i K
  · have eq := Z.1.eq_of_same_members S K (fun j => (add j).trans
      ⟨fun h => h.elim id (fun e => e.symm ▸ had),Or.inl⟩)
    exact (show PacksKeys_d pairs S w P X U F₀ z B R b Γ from eq.symm ▸ (read _).mp ih) sw live J tapes
  by_cases ne : ∃ c, M.mem c K
  · obtain_dep ⟨c,hc⟩ := ne
    obtain_dep ⟨h,l,T,split,last,old,route⟩ := key_split Z tapes add had hc
    have prev := (read _).mp ih (fun k hk => sw _ ((add _).mpr (.inl hk))) ⟨c,hc⟩ T old
    exact packing_insert Z hw py cart fam sub enum onto base grpX fix hi prev had add split last route
  have single a : M.mem a S ↔ a = i :=
    (add _).trans ⟨fun h => h.elim (fun ha => (ne ⟨a,ha⟩).elim) id,Or.inr⟩
  exact packing_singleton Z hw py cart fam sub enum onto base grpX fix hi single tapes

theoremₛ finite_packing (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    FinitePacking_d pairs := by
  intro w P X U F F₀ Y L z B R b G Γ hw py cart fam grp sub fix base E sm sw ne
  refine ⟨?_,packs_keys Z hw py cart fam sub enum onto base grp fix sm sw ne⟩
  obtain_dep ⟨k,hk⟩ := ne
  exact key_tapes Z hw sw hk

def finitePacking : Sentence := ⟨finitePacking_m,finitePacking_m_freeClosed⟩

theoremₛ derives_finitePacking : Derives ZFC finitePacking := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (finitePacking_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (finite_packing z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
