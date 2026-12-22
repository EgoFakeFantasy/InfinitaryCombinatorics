import Formalizations.UniversalNull.BoxWitness
import Formalizations.UniversalNull.JointFixed
import Formalizations.UniversalNull.TupleInvariant

/-! Density of the actual sample image in the fixed algebra. The same
row cannot occur on a nonempty opposing rectangle, even below a further
extension of that rectangle. -/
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
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : pow P w) (sys : System_d pairs w P X K L a B R)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (fam : Family_d pairs w P X F)
    (labels : Cond_order_d M K L K) (great : ∀ t, M.mem t K → ent t a L)
variable {τ : M.Domain}
    (fe : fin E) (index : TapeIndex_d M w E J)
    (single : UnaryBook_d pairs w P F π) (many : TensorBook_d pairs w P E J F π τ)
    (group : JointAction_d pairs w P X τ B R b A T C D V F G ψ)
    (hy : M.mem Y D) (inv : ∀ h, M.mem h G → ent Y Y h)
local_alias "lab" => Forest.Label_d M
variable {ξ : M.Domain} (ha : M.mem a K) (ck : Check_d M b w k)
variable {D₁ V₁ K₁ L₁ F₁ q₁ t₁ f₀ Z₁ ε : M.Domain}
    (rows : RowPower_d pairs E K L D₁ V₁)
    (hc : M.mem c C) (high : ∀ x, M.mem x C → ent x c S)
    (table : TupleTable_d pairs w P E J D₁ L B R b A k C I)
    (img : SampleImage_d zf D₁ V₁ ε C S c K₁ L₁ D V z I F₁ q₁ t₁ f₀ Z₁)
    (action : Action_d pairs D V G U)

include enum onto hw py sys ord top names pool step big reg fam labels great fe index single many group hy inv ha ck rows table img in
theoremₛ tuple_density (nz : Y ≠ z) :
    ∃ d, M.mem d D₁ ∧ ∃ H, ent d H F₁ ∧ H ≠ z ∧ ent H Y V := by
  obtain_dep ⟨I',Q,p,d,row,box,hp,fi,cols,yes⟩ :=
    positive_box Z enum onto hw py sys ord top names pool step big reg fam labels great fe index single many group hy inv ha ck nz
  have hd := (rows.1 d).mpr fi
  obtain_dep ⟨H,hH,dh⟩ := img.2.1.2.2 d hd
  have cl := ((img.2.2.1 d H).mp dh).2
  obtain_dep ⟨u,hu,du⟩ := img.1.1 d hd
  have ne : H ≠ z := fun eq => reg.2.1 u (eq ▸ occurrence_mem big cl hu du)
  refine ⟨d,hd,H,dh,ne,(reg.2.2 H Y).mpr ⟨hH,hy,?_⟩⟩
  intro x hx
  apply Classical.byContradiction
  intro no
  obtain ⟨xc,dense⟩ := (cl x).mp hx
  obtain_dep ⟨y,yx,avoid⟩ := gap_below Z reg hy xc no
  obtain_dep ⟨v,vy,r,hr,dr,vr⟩ := dense y yx
  obtain_dep ⟨U',Q',q,row',box',hq,tags,neg⟩ :=
    negative_box Z enum onto hw py sys ord top names step big reg labels fe index hy ck fi hr
      ((table d r).mp dr).2.2 ⟨vy.1,vy.2.1,vr⟩
      (fun l ly lv => avoid l ly (big.trans l v y (((reg.1 Y).mp hy).1 l ly).1 vy.1 yx.1 lv vy.2.2))
  have bad := same_row Z enum onto hw py sys ord top names pool step reg fam labels great fe index
    single many group hy inv row row' fi cols tags box box' hp hq yes neg
  exact KP.mem_irrefl_d kp w (bad.mp ((py w).mpr fun _ h => h))

include enum onto hw py sys ord top names pool step big reg fam labels great fe index single many group ha ck rows hc high table img action in
theoremₛ tuple_fixed (alg : BooleanZF.Cba_d pairs D V z)
    (src : Cond_order_d M D₁ V₁ D₁) (he : M.mem ε D₁) (highE : ∀ d, M.mem d D₁ → ent d ε V₁)
    (small : Forest.Regular_d M D₁ V₁ K₁ L₁ z) : U = Z₁ := by
  have sub := tuple_invariant Z hw py index ord top names pool step big ck enum onto reg hc high
    table img single many group action
  have old : Compression.Old_d pairs D V z Z₁ := by
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,old⟩ := img
    exact old
  apply Birth.dense_fixed Z alg action old sub
  intro Y fy nz
  obtain ⟨hy,inv⟩ := (action.2.2.2.2 Y).mp fy
  obtain_dep ⟨d,_,H,dh,ne,le⟩ :=
    tuple_density Z enum onto hw py sys ord top names pool step big reg fam labels great fe index single many group hy inv ha ck rows table img nz
  have member := principal_sample Z enum onto src he highE big hc high reg alg small
    (fun p x h => ((table p x).mp h).1) img dh
  exact ⟨H,member,ne,le⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
