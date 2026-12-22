import Formalizations.UniversalNull.BoxSide
import Formalizations.UniversalNull.CellShrink

/-! Expand the selected track only. Disjointness of the cells makes
the permutation act as the identity on every other track. -/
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

include hw py fe row in
theoremₛ free_key (hi : M.mem i w) :
    ∃ l, M.mem l w ∧ M.MemberSubset i l ∧
      ∀ j A, ent j A Q → ∀ y, M.mem y A → ∀ x, M.mem x P → ¬ Unary_d pairs w l x y := by
  obtain_dep ⟨r,hr,bound⟩ := row_bound Z hw fe row
  obtain_dep ⟨s,ss,hs⟩ := hw.1.2 r hr
  obtain_dep ⟨l,hl,il,sl⟩ := join_nat Z hw hi hs
  refine ⟨l,hl,il,?_⟩
  intro j A ja y hy x hx ux
  obtain_dep ⟨u,ur,_,_,_,_,tube⟩ := bound j A ja
  obtain_dep ⟨_,t,ht,ut,_⟩ := (tube y).mp hy
  have hu := (hw.isOrdinal kp).transitive r hr u ur
  have eq := (unary_decode Z hw py hl hu hx ht ux ut).1
  exact KP.mem_irrefl_d kp l (sl l ((ss l).mpr (.inl (eq.symm ▸ ur))))

include hw py row edge cell away stay in
theoremₛ shrink_idle {j A : M.Domain} (jc : j ≠ c) (ja : ent j A Q) :
    CellPass_d pairs w P f A A := by
  obtain_dep ⟨u,hu,i,hi,a,_,tube⟩ := row.2.1 j A ja
  refine idle_pass Z hw py hu hi tube ?_
  intro x hx ag
  obtain_dep ⟨y,hy,ux⟩ := unary_make Z hw py hu x
  have ya := (tube y).mpr ⟨hy,x,hx,ux,ag⟩
  refine stay u x hu hx (fun e => away j A ja y ya x hx (e ▸ ux)) ?_
  intro e dx
  have yo := (cell y).mpr ⟨hy,x,hx,e ▸ ux,dx⟩
  exact jc (Z.1.eq_of_same_members _ _ (row.2.2 j c A O y ja edge ya yo))

include enum onto hw py ord top names pool step reg fe index single many group hy inv row edge hk hn cell box cu hm nm dv subcell sub away stay in
theoremₛ shrink_side (hf : M.mem f F) (carry : Carries_d pairs w P f k m v k n d)
    (hp : M.mem p B) (side : ForceSide_d M B R b w Y U p i) :
    ∃ q, M.mem q B ∧ Reindexed_d M w P f p q ∧ ForceSide_d M B R b w Y I q i := by
  obtain_dep ⟨_,_,ff⟩ := row.1
  let Φ j A B := ent j B Q ∧ ((j = c ∧ A = O') ∨ (j ≠ c ∧ A = B))
  have atC : Φ c O' O := ⟨edge,.inl ⟨rfl,rfl⟩⟩
  have other j A (ja : ent j A Q) (ne : j ≠ c) : Φ j A A := ⟨ja,.inr ⟨ne,rfl⟩⟩
  refine box_side Z enum onto hw py ord top names pool step reg fe index single many group hy inv
    (Φ := Φ) ?_ ?_ ?_ ?_ hf cu hp side
  · intro j hj
    by_cases e : j = c
    · exact e.symm ▸ (show ∃ A B, Φ c A B from ⟨O',O,atC⟩)
    obtain_dep ⟨A,_,ja⟩ := ff.2.2 j hj
    exact ⟨A,A,other j A ja e⟩
  · rintro j A B ⟨jb,h⟩
    refine ⟨ff.input_mem_of_pairMember jb,?_⟩
    rcases h with ⟨rfl,rfl⟩ | ⟨ne,rfl⟩
    · obtain rfl := ff.1.2 _ B O jb edge
      exact ⟨k,hk,k,hk,m,hm,n,hn,v,d,subcell,cell,carry⟩
    exact shrink_idle Z hw py row edge cell away stay ne jb
  · intro u
    rw [sub u,box u]
    constructor
    · rintro ⟨⟨hu,all⟩,here⟩
      refine ⟨hu,?_⟩
      rintro j A B ⟨jb,(⟨rfl,rfl⟩|⟨_,rfl⟩)⟩
      · exact here
      exact all j _ jb
    rintro ⟨hu,all⟩
    have here := all c O' O atC
    refine ⟨⟨hu,?_⟩,here⟩
    intro j A ja
    by_cases e : j = c
    · subst j
      obtain rfl := ff.1.2 _ A O ja edge
      intro y hy ty
      obtain_dep ⟨_,x,hx,ux,vx⟩ := (subcell y).mp (here y hy ty)
      exact (cell y).mpr ⟨hy,x,hx,ux,link dv (trim nm vx)⟩
    exact all j A A (other j A ja e)
  intro u
  rw [box u]
  refine and_congr Iff.rfl ⟨fun h j _ B ok => h j B ok.1,?_⟩
  intro all j A ja
  by_cases e : j = c
  · subst j
    obtain rfl := ff.1.2 _ A O ja edge
    exact all c O' _ atC
  exact all j A A (other j A ja e)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
