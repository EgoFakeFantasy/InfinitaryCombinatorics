import Formalizations.UniversalNull.SectionRestrict
import Formalizations.UniversalNull.ProjectedDigits
import Formalizations.UniversalNull.ProjectPanel
import Formalizations.UniversalNull.AccurateColumns

/-! The voter comparison needs only inclusion for the order on opens and the pullback implication. Both survive when a completion ceases to be complete. -/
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
open Forest Insertion Samples Samples.Pricing Samples.Mesh Samples.Average Samples.Disintegration Birth BooleanZF
variable (op : OrderedOpens_d M E z)
    (emb : Bh_d pairs B S z A E z L)
    (rel : ∀ X X', ent X X' L → ∀ c, M.mem c X' → ∃ t, M.mem t X ∧ ent c t q)
    (ag : ProjectedDigits_d M w T U h q)
    (pan : Panel_d pairs A E z J F)
    (proj : Panel_d pairs B S z J G)
    (lift : ∀ j, M.mem j J → ∀ X x, ent X x L →
      (Samples.Vote_d M G X j ↔ Samples.Vote_d M F x j))
    (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)

include op emb rel ag pan proj lift hw tr ultra in
theoremₛ mapped_means (xy : ent x y h)
    (a : Column_d pairs w J G T x f) (b : Column_d pairs w J F U y g)
    (mr : Mean_d pairs w H f r) (ms : Mean_d pairs w H g s) :
    ValueEq_d M r s := by
  apply mean_eq Z hw tr ultra a.1 b.1 mr ms
  intro j hj
  obtain_dep ⟨W,_,jw⟩ := proj.choose_spec.2.1.2.2 _ hj
  obtain_dep ⟨P,_,jp⟩ := pan.choose_spec.2.1.2.2 _ hj
  have st := pan.choose_spec.2.2 _ _ jp
  have p := reading_at Z a hj jw
  have d := reading_at Z b hj jp
  have near n i l (ni : ent n i (atVoter Z a.1 hj)) (nl : ent n l (atVoter Z b.1 hj)) :
      (∀ t, M.mem t i → M.mem t l ∨ t = l) ∧ (∀ t, M.mem t l → M.mem t i ∨ t = i) := by
    have hn := p.1.1.input_mem_of_pairMember ni
    have hi := p.1.1.output_mem_of_pairMember ni
    have hl := d.1.1.output_mem_of_pairMember nl
    obtain ⟨X,hx,mx⟩ := (p.2 _ hn _ hi).mp ni
    obtain ⟨Z₁,hz,mz⟩ := (d.2 _ hn _ hl).mp nl
    obtain_dep ⟨X',_,xx⟩ := emb.function.2.2 _ (proj.choose_spec.2.2 _ _ jw |>.1.1 _ hx)
    have hx' := (vote_at Z pan jp _).mp ((lift _ hj _ _ xx).mp ((vote_at Z proj jw _).mpr hx))
    obtain ⟨c,cx,cz,_⟩ := three_open_votes Z op st hx' hz hz
    obtain_dep ⟨t,tx,ct⟩ := rel _ _ xx c cx
    exact ag _ _ xy _ hn _ hi _ hl _ _ mx mz ⟨c,cz,t,tx,ct⟩
  exact ⟨fun _ _ _ c d => (near _ _ _ c d).1,fun _ _ _ d c => (near _ _ _ c d).2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
