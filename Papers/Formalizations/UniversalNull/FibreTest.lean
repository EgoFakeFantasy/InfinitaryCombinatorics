import Formalizations.UniversalNull.TestCapture
import Formalizations.UniversalNull.RandomTest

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
open RandomInput Forest
variable {Γ : M.Domain → Prop}
variable (sys : Fibres M B R B D S) (hd : M.mem d D)
    (rel : ∀ x y, ent x y V ↔ M.mem x d ∧ M.mem y d ∧ ent x y R)
local_alias "Mid" => extension_l M zf d V d Γ

namespace Fibres
include Z sys hd rel in
theoremₛ isolate (g : Generic_d M d R B Γ) : Generic_d M d V d Γ := by
  have nz x (hx : M.mem x d) : x ≠ d := fun eq => KP.mem_irrefl_d kp d (eq ▸ hx)
  have small x (gx : Γ x) := (g.proper _ gx).1
  refine ⟨fun x gx => ⟨small x gx,nz x (small x gx)⟩,g.inhabited,
    fun x y gx hy xy => g.upward _ _ gx hy ((rel x y).mp xy).2.2,?_,?_⟩
  · intro x y gx gy
    obtain_dep ⟨r,gr,rx,ry⟩ := g.directed x y gx gy
    exact ⟨r,gr,(rel _ _).mpr ⟨small _ gr,small _ gx,rx⟩,
      (rel _ _).mpr ⟨small _ gr,small _ gy,ry⟩⟩
  intro x gx F dense
  apply g.meets x gx F
  intro q hq
  obtain_dep ⟨r,hr,hf⟩ := dense q ⟨hq.1,nz _ hq.1,(rel _ _).mpr ⟨hq.1,small _ gx,hq.2.2⟩⟩
  exact ⟨r,⟨hr.1,(sys.inside _ hd _ hr.1).2,((rel _ _).mp hr.2.2).2.2⟩,hf⟩
end Fibres

include hw py in
theoremₛ fibre_test (ord : Cond_order_d M d V d) (g : Generic_d M d V d Γ) (gp : Γ p)
    (ι : M.Domain → (Mid).Domain) (chk : ∀ x t, Check_d M p x t → Qval_d M d V d Γ t (ι x))
    (full : ∀ x y, (Mid).mem y (ι x) ↔ ∃ a, M.mem a x ∧ ι a = y) (inj : Function.Injective ι)
    (bk : Book_d M w P T) (sr : M.SuccessorOf r j) (flags : Flags pairs w T j W Γ)
    {Q' : (Mid).Domain} (py' : (Mid).IsPowerSetOf Q' (ι w)) :
    ∃ O, Open_d (Mid) (ι w) Q' O ∧ Light_d (pairing (preserves_zfc_l ord Z g)) (ι w) Q' (ι r) O ∧
      ∀ x, (Mid).mem x O ↔ (Mid).mem x Q' ∧ ∃ b, M.mem b T ∧
        Flag M W Γ b ∧ InTree_d (Mid) (ι w) (ι b) x := by
  have nz := preserves_zfc_l ord Z g
  obtain_dep ⟨U,sub,rows⟩ := evaluate_rows Z ord g gp ι chk full inj T W
  have code := (flags_iff Z hw py nz ι inj full bk rows sub).mpr flags
  obtain_dep ⟨O,op,light,read⟩ := read_new_test Z hw py nz ι inj full bk py' sr code
  exact ⟨O,op,light,fun x => (read x).trans
    (and_congr Iff.rfl (entered_iff ι full rows sub))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
