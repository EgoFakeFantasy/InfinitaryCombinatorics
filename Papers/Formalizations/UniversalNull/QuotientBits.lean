import Formalizations.UniversalNull.DecisionComplement
import Formalizations.UniversalNull.MatrixValue
import Formalizations.UniversalNull.TwinProjection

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
variable {Γ : M.Domain → Prop} {N : Structure.{u}} (zn : N.Models ZFC)
    (ι : M.Domain → N.Domain) (inj : Function.Injective ι)
    (all : ∀ x y, N.mem y (ι x) ↔ ∃ r, M.mem r x ∧ ι r = y)
    {A' Q' U' : N.Domain} (gs : ∀ y, N.mem y A' ↔ ∃ p, Γ p ∧ ι p = y)
local_alias "im" => image_member_l ι inj all
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) zn.1
variable (read : ∀ y, N.mem y Q' ↔ ∃ p, M.mem p s ∧ Accepted M G Γ p ∧ ι p = y)
    {V' : N.Domain} (ord : Cond_order_d N Q' V' Q')
    (transfer : ∀ p q, N.mem (ι p) Q' → N.mem (ι q) Q' →
       (Entry_d N (ι p) (ι q) V' ↔ ent p q R))

include Z zn inj all read ord transfer in
theoremₛ quotient_bits (sub : ∀ p, M.mem p s → M.mem p B ∧ p ≠ B)
    (low : ∀ n, M.mem n w → Lower_d M B R B (fun p => RowBit_d M H i n p)) :
    ∃ H' K', RowQuotient.Bits N (ι w) Q' V' H' K' ∧
      ∀ n p, M.mem n w → N.mem (ι p) Q' → (Entry_d N (ι n) (ι p) H' ↔ RowBit_d M H i n p) := by
  let w' := ι w
  let I' := ι i
  let A := ι H
  obtainₛ T',join := ⟪w' ∪ Q'⟫
  obtainₛ H',_gr,bits := ⟪n,p ∈ T' | n ∈ w' ∧ p ∈ Q' ∧ rowBit_sat_l(A,I',n,p)⟫ using (pairing zn)
  have law n p (hn : M.mem n w) (hp : N.mem (ι p) Q') :
      Entry_d N (ι n) (ι p) H' ↔ RowBit_d M H i n p := by
    have nw := (im).mpr hn
    refine (bits _ _).trans ⟨fun h => (checked_bit Z zn ι inj all).mp h.2.2.2.2,?_⟩

    intro yes
    exact ⟨(join _).mpr (.inl nw),(join _).mpr (.inr hp),nw,hp,
      (checked_bit Z zn ι inj all).mpr yes⟩
  have down : ∀ p q, N.mem p Q' → N.mem q Q' → Entry_d N q p V' →
      ∀ x, Entry_d N x p H' → Entry_d N x q H' := by
    intro x y hx hy yx t tx
    obtain_dep ⟨p,hp,_,rfl⟩ := (read x).mp hx
    obtain_dep ⟨q,hq,_,rfl⟩ := (read y).mp hy
    obtain_dep ⟨n,hn,rfl⟩ := (all w t).mp ((bits _ _).mp tx).2.2.1
    exact (law n q hn hy).mpr (low _ hn p q (sub _ hp).1
      ⟨(sub _ hq).1,(sub _ hq).2,(transfer _ _ hy hx).mp yx⟩ ((law _ _ hn hx).mp tx))
  obtain_dep ⟨K',good⟩ := decision_complement zn ord down (ι w)
  exact ⟨H',K',good,law⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
