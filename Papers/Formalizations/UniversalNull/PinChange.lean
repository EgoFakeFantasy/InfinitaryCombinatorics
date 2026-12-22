import Formalizations.UniversalNull.CellPaint

/-! Repaint the entire current cell with one of its terminal labels.
This strengthens the original bound and preserves all earlier pins. -/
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
variable (row : CellRow_d pairs w P E Q)
    (edge : ent c O Q) (hk : M.mem k w) (hn : M.mem n w) (cell : KeyTube_d pairs w P k n d O)
    (other : M.MemberSubset N E) (new : ¬ M.mem c N)
    (ins : ∀ x, M.mem x H ↔ M.mem x N ∨ x = c)

include Z row edge cell new in
theoremₛ away_pin (pins : Pins_d pairs w P K Q N p)
    (keep : ∀ j x, M.mem x P → (j = k → ¬ Agree_d M n d x) →
      ∀ y, lab p j x y → lab q j x y) : Pins_d pairs w P K Q N q := by
  intro i hi U ui
  obtain_dep ⟨t,ht,col⟩ := pins i hi U ui
  refine ⟨t,ht,?_⟩
  intro y hy j hj x hx uy
  refine keep j x hx ?_ t (col y hy j hj x hx uy)
  rintro rfl ag
  obtain_dep ⟨_,_,_,_,_,_,here⟩ := row.2.1 i U ui
  have yo := (cell y).mpr ⟨((here y).mp hy).1,x,hx,uy,ag⟩
  exact new ((Z.1.eq_of_same_members i c (row.2.2 i c U O y ui edge hy yo)) ▸ hi)

include Z row edge ins in
theoremₛ insert_pin (pins : Pins_d pairs w P K Q N p) (ht : M.mem t K)
    (col : Color_d pairs w P O p t) : Pins_d pairs w P K Q H p := by
  intro i hi U ui
  rcases (ins i).mp hi with h|rfl
  · exact pins i h U ui
  obtain_dep ⟨_,_,ff⟩ := row.1
  exact ⟨t,ht,(ff.1.2 _ O U edge ui) ▸ col⟩

include hw py sys row edge hk hn cell new ins in
theoremₛ repaint (hp : M.mem p B) (hq : M.mem q B) (qp : ent q p R)
    (base : Pins_d pairs w P K Q H p) (pins : Pins_d pairs w P K Q N q)
    (ht : M.mem t K) (hv : M.mem v P) (dv : Agree_d M n d v) (vt : lab q k v t) :
    ∃ r, M.mem r B ∧ ent r p R ∧ Pins_d pairs w P K Q H r ∧ ConstantOn_d M P k n d r t ∧
      ∀ j x, M.mem x P → (j = k → ¬ Agree_d M n d x) → ∀ y, lab q j x y → lab r j x y := by
  obtain_dep ⟨e,_,col⟩ := base c ((ins c).mpr (.inr rfl)) O edge
  have pe := (color_iff Z hw py hk cell).mp col
  have down := ((sys.2.2 q p).mp qp).2.2
  have te := down k hk v hv t e vt (pe v hv dv)
  obtain_dep ⟨r,hr,put,keep⟩ := paint_cell Z hw sys hk hn hq ht d
  have old := away_pin Z row edge cell new pins keep
  refine ⟨r,hr,(sys.2.2 r p).mpr ⟨hr,hp,?_⟩,
    insert_pin Z row edge ins old ht ((color_iff Z hw py hk cell).mpr put),put,keep⟩
  intro j hj x hx y z ry pz
  have fr := ((sys.2.1 r).mp hr).1
  by_cases inA : j = k ∧ Agree_d M n d x
  · obtain ⟨rfl,ag⟩ := inA
    rw [Forest.unique Z fr ry (put x hx ag),Forest.unique Z ((sys.2.1 p).mp hp).1 pz (pe x hx ag)]
    exact te
  obtain_dep ⟨s,_,qs⟩ := lookup Z sys.1 ((sys.2.1 q).mp hq).1 hj hx
  rw [Forest.unique Z fr ry (keep j x hx (fun e h => inA ⟨e,h⟩) s qs)]
  exact down j hj x hx s z qs pz

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
