import Formalizations.UniversalNull.AccurateMarks
import Formalizations.UniversalNull.CheckedFloor
import Formalizations.UniversalNull.ConcentratedMean

/-! A common lower bound of three votes is enough. No completeness assumption on the old algebra in the new model is used. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
variable {α₀ β₀ γ₀ β₁ α₁ τ₀ τ₁ χ φ Ω : M.Domain}
open Forest Insertion Samples.Disintegration RandomInput
variable (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (pf : Profile_d pairs w J f) (pg : Profile_d pairs w J g) (ph : Profile_d pairs w J h)

include Z in
theoremₛ three_open_votes (op : OrderedOpens_d M S z) (st : Birth.State_d pairs B S z V)
    (uv : M.mem U V) (xv : M.mem X V) (yv : M.mem Y V) :
    ∃ p, M.mem p U ∧ M.mem p X ∧ M.mem p Y := by
  obtain_dep ⟨a,av,ax,ay⟩ := st.1.2.2.2 _ xv _ yv
  obtain_dep ⟨c,cv,cu,ca⟩ := st.1.2.2.2 _ uv _ av
  have live : ∃ p, M.mem p c := by
    by_contra no
    have eq := Z.1.eq_of_same_members c z fun p =>
      ⟨fun h => (no ⟨p,h⟩).elim,fun h => (op.1 p h).elim⟩
    exact st.1.2.1 (eq ▸ cv)
  obtain ⟨p,hp⟩ := live
  have pa := op.2 _ _ ca _ hp
  exact ⟨p,op.2 _ _ cu _ hp,op.2 _ _ ax _ pa,op.2 _ _ ay _ pa⟩

theoremₛ two_mesh (k l : Mesh Z hw) (near : TwoUnits_d M w k.val l.val) :
    k ≤ l + (1+1) := by
  obtain ⟨j,hj,a,b⟩ := near
  let d : Mesh Z hw := ⟨j,hj⟩
  have step (x y : Mesh Z hw) (h : ∀ i, M.mem i x.val → M.mem i y.val ∨ i = y.val) : x ≤ y+1 := by
    apply inc Z
    intro i hi
    exact (Mesh.succ y i).mpr ((h i hi).imp_right fun e => by rw [e]; exact fun _ => Iff.rfl)
  rw [← add_assoc]
  exact le_trans (step k d a) (add_le_add_left (step d l b) _)

include hw in
theoremₛ accurate_columns (op : OrderedOpens_d M S z)
    (pan : Panel_d pairs B S z J F) (a : Column_d pairs w J F T x f) (b : Column_d pairs w J F T y g)
    (n : Mesh Z hw) (acc : AccurateBelow_d M w B T x y n.val U)
    (hj : M.mem j J) (vote : Samples.Vote_d M F U j) :
    term Z a.1 n hj ≤ term Z b.1 n hj + (1+1) := by
  obtain_dep ⟨V,jv,uv⟩ := vote
  obtain_dep ⟨_,_,_,states⟩ := pan
  have st := states _ _ jv
  have rd := reading_at Z a hj jv
  have rd' := reading_at Z b hj jv
  obtain_dep ⟨X,xv,mx⟩ := (rd.2 _ n.mem _ (digit rd.1 n).mem).mp (digit_entry rd.1 n)
  obtain_dep ⟨Y,yv,my⟩ := (rd'.2 _ n.mem _ (digit rd'.1 n).mem).mp (digit_entry rd'.1 n)
  exact two_mesh Z hw _ _ (acc _ (digit rd.1 n).mem _ (digit rd'.1 n).mem
    _ (st.1.1 _ xv) _ (st.1.1 _ yv) mx my (three_open_votes Z op st uv xv yv))

include hw tr ultra in
theoremₛ accurate_means (op : OrderedOpens_d M S z)
    (pan : Panel_d pairs B S z J F) (a : Column_d pairs w J F T x f) (b : Column_d pairs w J F T y g)
    (mr : Mean_d pairs w H f r) (ms : Mean_d pairs w H g s)
    (n : Mesh Z hw) (acc : AccurateBelow_d M w B T x y n.val U)
    (lim : Limit_d pairs w H F U v) (hu : UnitReal_d pairs w u) (uv : ValueLE_d M u v)
    (large : n ≤ digit hu n + 1) :
    digit (mean_real Z hw tr a.1 mr) n ≤ digit (mean_real Z hw tr b.1 ms) n +
      ((1+1)+(1+1)+(1+1)+1) :=
  concentrated_mean Z hw tr ultra a.1 b.1 mr ms lim hu uv n (1+1) large
    (fun _ hj vote => accurate_columns Z hw op pan a b n acc hj vote)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
