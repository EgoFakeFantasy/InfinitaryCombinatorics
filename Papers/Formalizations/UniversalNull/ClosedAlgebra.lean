import Formalizations.UniversalNull.Preservation

/-! The inherited order makes an internally complete subalgebra a CBA, with the same bottom, meets and complements. -/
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
open Compression BooleanZF
variable (alg : Cba_d pairs D V z) (closed : Old_d pairs D V z Q)

include alg closed

theoremₛ closed_order : Order_d pairs Q V :=
  ⟨fun x hx => alg.order.refl x (closed.1 _ hx),
    fun x y t hx hy ht => alg.order.trans x y t (closed.1 _ hx) (closed.1 _ hy) (closed.1 _ ht),
    fun x y hx hy => alg.order.antisymm x y (closed.1 _ hx) (closed.1 _ hy)⟩

omit alg in
theoremₛ closed_meet (hx : M.mem x Q) (hy : M.mem y Q) (meet : Meet_d pairs D V x y d) :
    Meet_d pairs Q V x y d :=
  ⟨closed.2.2.1 _ hx _ hy _ meet,fun _ h => meet.2 _ (closed.1 _ h)⟩

theoremₛ closed_imp (hx : M.mem x Q) (imp : Imp_d pairs D V x y d)
    (hc : M.mem c Q) (test : ∀ t, M.mem t Q → (ent t c V ↔ ent t d V)) :
    Imp_d pairs Q V x y c := by
  refine ⟨hc,?_⟩
  intro t ht
  obtain ⟨u,meet⟩ := alg.meet t x (closed.1 _ ht) (closed.1 _ hx)
  have cut := closed_meet Z closed ht hx meet
  refine (test _ ht).trans ((imp.adjoint_l pairs alg.order (closed.1 _ ht) meet).trans
    ⟨?_,fun le => le u cut⟩)
  intro uy v meet'
  exact cut.unique_l pairs (closed_order Z alg closed) meet' ▸ uy

theoremₛ closed_algebra : Cba_d pairs Q V z := by
  obtainₛ E,empty := ⟪x ∈ Q | x ∉ Q⟫
  have none x (h : M.mem x E) : False := ((empty _).mp h).2 ((empty _).mp h).1
  have hz := closed.2.1 E (fun _ h => (none _ h).elim) z
    ⟨alg.bot_mem,fun _ h => (none _ h).elim,fun _ h _ => alg.bot_le _ h⟩
  have ord := closed_order Z alg closed
  have neg {x n} (hx : M.mem x Q) (nn : Imp_d pairs Q V x z n) : Imp_d pairs D V x z n := by
    obtain ⟨a,na⟩ := alg.imp x z (closed.1 _ hx) alg.bot_mem
    have ha := closed.2.2.2 _ hx _ na
    have eq := (closed_imp Z alg closed hx na ha (fun _ _ => Iff.rfl)).unique_l pairs ord nn
    exact eq ▸ na
  refine ⟨⟨ord,hz,fun _ h => alg.bot_le _ (closed.1 _ h),?_,?_,?_⟩,?_⟩
  · intro a b ha hb
    obtain ⟨t,m⟩ := alg.meet a b (closed.1 _ ha) (closed.1 _ hb)
    exact ⟨t,closed_meet Z closed ha hb m⟩
  · intro a b ha hb
    obtain ⟨d,imp⟩ := alg.imp a b (closed.1 _ ha) (closed.1 _ hb)
    obtainₛ L,cut := ⟪x ∈ Q | entry_sat_l(x,d,V)⟫
    have sub : M.MemberSubset L Q := fun _ h => ((cut _).mp h).1
    obtain ⟨c,sup⟩ := alg.sup L (fun _ h => closed.1 _ (sub _ h))
    have cd := sup.2.2 d imp.1 (fun _ h => ((cut _).mp h).2)
    exact ⟨c,closed_imp Z alg closed ha imp (closed.2.1 _ sub _ sup) fun t ht =>
      ⟨fun tc => alg.order.trans _ _ _ (closed.1 _ ht) sup.1 imp.1 tc cd,
       fun td => sup.2.1 _ ((cut _).mpr ⟨ht,td⟩)⟩⟩
  · intro a b c ha ab bc
    exact alg.double_neg _ _ _ (closed.1 _ ha) (neg ha ab) (neg ab.1 bc)
  intro L sub
  obtain ⟨c,sup⟩ := alg.sup L (fun _ h => closed.1 _ (sub _ h))
  exact ⟨c,closed.2.1 _ sub _ sup,sup.2.1,fun _ h => sup.2.2 _ (closed.1 _ h)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
