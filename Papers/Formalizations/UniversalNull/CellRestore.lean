import Formalizations.UniversalNull.PinChange
import Formalizations.UniversalNull.ShrinkBox

/-! Restore the original labels exactly on the part evacuated to the
fresh key. The moved condition is the top label there. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w) (sys : System_d pairs w P X K L a B R)
    (labels : Cond_order_d M K L K) (great : ∀ t, M.mem t K → ent t a L)
local_alias "lab" => Forest.Label_d M

include hw sys labels great in
theoremₛ restore_labels (hk : M.mem k w) (hp : M.mem p B) (hq : M.mem q B)
    (cl : Clopen_d M w P U)
    (evacuated : ∀ x, M.mem x U → lab q k x a)
    (down : ∀ j, M.mem j w → ∀ x, M.mem x P → (j = k → ¬ M.mem x U) →
      ∀ t s, lab q j x t → lab p j x s → ent t s L) :
    ∃ r, M.mem r B ∧ ent r p R ∧ ent r q R ∧ (∀ x, M.mem x U → ∀ y, lab p k x y → lab r k x y) ∧
      ∀ j x, (j = k → ¬ M.mem x U) → ∀ y, lab q j x y → lab r j x y := by
  obtain_dep ⟨fp,m,hm,lp⟩ := (sys.2.1 p).mp hp
  have fq := ((sys.2.1 q).mp hq).1
  obtain_dep ⟨r,hr,put,keep⟩ := splice_key Z hw sys hk hq cl fp hm lp
  have fr := ((sys.2.1 r).mp hr).1
  refine ⟨r,hr,(sys.2.2 r p).mpr ⟨hr,hp,?_⟩,(sys.2.2 r q).mpr ⟨hr,hq,?_⟩,put,keep⟩
  · intro j hj x hx t s rt ps
    by_cases here : j = k ∧ M.mem x U
    · obtain ⟨rfl,hu⟩ := here
      rw [Forest.unique Z fr rt (put x hu s ps)]
      exact labels.refl s (label_mem Z fp ps)
    have out : j = k → ¬ M.mem x U := fun e h => here ⟨e,h⟩
    obtain_dep ⟨u,_,qu⟩ := lookup Z sys.1 fq hj hx
    rw [Forest.unique Z fr rt (keep j x out u qu)]
    exact down j hj x hx out u s qu ps
  intro j hj x hx t s rt qs
  by_cases here : j = k ∧ M.mem x U
  · obtain ⟨rfl,hu⟩ := here
    rw [Forest.unique Z fq qs (evacuated x hu)]
    exact great t (label_mem Z fr rt)
  rw [Forest.unique Z fr rt (keep j x (fun e h => here ⟨e,h⟩) s qs)]
  exact labels.refl s (label_mem Z fq qs)

variable (row : CellRow_d pairs w P E Q)
    (edge : ent c O Q) (hk : M.mem k w) (hn : M.mem n w) (cell : KeyTube_d pairs w P k n d O)
    (other : M.MemberSubset N E) (new : ¬ M.mem c N)
    (ins : ∀ x, M.mem x H ↔ M.mem x N ∨ x = c)
variable {O' : M.Domain}
    (box : TrackBox_d M w P J Q U) (cu : Clopen_d M w P U)
    (hm : M.mem m w) (nm : M.MemberSubset n m) (dv : Agree_d M n d v)
    (subcell : KeyTube_d pairs w P k m v O') (sub : Subregion_d M w P J c U O' I)
    (hl : M.mem l w)
    (away : ∀ j A, ent j A Q → ∀ y, M.mem y A → ∀ x, M.mem x P → ¬ Unary_d pairs w l x y)
    (stay : ∀ j x, M.mem j w → M.mem x P → j ≠ l → (j = k → ¬ Agree_d M n d x) →
      Point_d M f j x j x)
include row edge cell new away stay in
theoremₛ moved_pins (pins : Pins_d pairs w P K Q N p) (mv : Reindexed_d M w P f p q) :
    Pins_d pairs w P K Q N q := by
  intro j hj A ja
  obtain_dep ⟨t,ht,col⟩ := pins j hj A ja
  refine ⟨t,ht,?_⟩
  intro y hy u hu x hx ux
  have ul : u ≠ l := fun eq => away j A ja y hy x hx (eq ▸ ux)
  have out : u = k → ¬ Agree_d M n d x := by
    intro e ag
    obtain_dep ⟨_,_,_,_,_,_,ct⟩ := row.2.1 j A ja
    have yo := (cell y).mpr ⟨((ct y).mp hy).1,x,hx,e ▸ ux,ag⟩
    exact new ((Z.1.eq_of_same_members j c (row.2.2 j c A O y ja edge hy yo)) ▸ hj)
  exact (mv u hu x hx u hu x hx (stay u x hu hx ul out) t).mpr (col y hy u hu x hx ux)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
