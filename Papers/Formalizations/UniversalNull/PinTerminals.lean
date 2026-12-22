import Formalizations.UniversalNull.PinStep
import Formalizations.UniversalNull.TrackPartition

/-! Process all the terminal pieces at a common level by internal
finite induction. A visited piece retains its decision by monotonicity.
The label at an unvisited terminal remains constant. -/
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
variable (ih : ResetPins_d pairs w P K Q B R b Y U N)
    (hp : M.mem p B) (base : Pins_d pairs w P K Q H p)
    (no : ¬ ∃ q, M.mem q B ∧ ent q p R ∧ Pins_d pairs w P K Q H q ∧ ForceSide_d M B R b w Y U q i)
    (rev : M.mem w j ↔ ¬ M.mem w i)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Visited_d / visited_m (B R b w P K Q Y N k m I σ j q A) in M using I₀ :=
  ⟪∃ u ∈ B, entry_sat_l(u,q,R) ∧ pins_sat_l(w,P,K,Q,N,u) ∧
    (∀ v ∈ A, ∀ X, entry_sat_l(v,X,σ) → forceSide_sat_l(B,R,b,w,Y,X,u,j)) ∧
    ∀ v ∈ I, v ∉ A → ∃ e ∈ K, constantOn_sat_l(P,k,m,v,u,e)⟫

variable {σ C₀ P₀ : M.Domain}

include enum onto hw py sys ord top names pool step reg fam labels great fe index single many group hy inv row edge hk hn cell new ins box cu hm nm ih hp base no rev in
theoremₛ pin_terminals (hq : M.mem q B) (qp : ent q p R) (pins : Pins_d pairs w P K Q N q)
    (lev : Level_d M w P a q m) (words : pow P₀ m)
    (cut : ∀ v, M.mem v I ↔ M.mem v P₀ ∧ Agree_d M n d v)
    (ff : fn σ I C₀) (range : ∀ X, M.mem X C₀ ↔ ∃ v, ent v X σ)
    (read : ∀ v X, ent v X σ → ∃ A', KeyTube_d pairs w P k m v A' ∧ Subregion_d M w P J c U A' X) :
    ∃ u, M.mem u B ∧ ent u q R ∧ ∀ X, M.mem X C₀ → ForceSide_d M B R b w Y X u j := by
  obtainₛ I',power := ⟪𝒫(I)⟫
  obtainₛ D',get := ⟪L' ∈ I' | visited_sat_l(B,R,b,w,P,K,Q,Y,N,k,m,I,σ,j,q,L')⟫ using pairs
  have fi := ZF.finite_subset_l pairs zf (small_words Z hw hm words) (fun x h => ((cut x).mp h).1)
  have real v (hv : M.mem v I) := (py v).mpr (fun i h =>
    (hw.isOrdinal kp).transitive m hm i ((words v).mp ((cut v).mp hv).1 i h))
  suffices all : Visited_d pairs B R b w P K Q Y N k m I σ j q I by
    obtain_dep ⟨u,hu,uq,_,paid,_⟩ := all
    refine ⟨u,hu,uq,?_⟩
    intro X hx
    obtain_dep ⟨v,vx⟩ := (range X).mp hx
    exact paid v (ff.input_mem_of_pairMember vx) X vx
  refine finite_requirements Z hw fi power get ?_ ?_
  · intro T' empty
    refine ⟨q,hq,ord.refl q hq,pins,fun x h => (empty x h).elim,?_⟩
    intro v hv _
    have vp := real v hv
    obtain_dep ⟨e,he,ve⟩ := lookup Z sys.1 ((sys.2.1 q).mp hq).1 hk vp
    exact ⟨e,he,fun x hx ag => lev.2 k hk v vp x hx ag e ve⟩
  rintro I₀ v I₁ _ hv ⟨u,hu,uq,pin,prev,rest⟩ add
  by_cases old : M.mem v I₀
  · have eq := Z.1.eq_of_same_members I₁ I₀ (fun x => (add x).trans
      ⟨fun h => h.elim id (fun e => e.symm ▸ old),Or.inl⟩)
    subst I₁
    exact ⟨u,hu,uq,pin,prev,rest⟩
  obtain_dep ⟨e,he,con⟩ := rest v hv old
  obtain_dep ⟨Y',_,vy⟩ := ff.2.2 v hv
  obtain_dep ⟨A',ca,sub'⟩ := read v Y' vy
  obtain_dep ⟨r,hr,ru,cols,pay,keep⟩ := pin_step Z enum onto hw py sys ord top names pool step reg fam
    labels great fe index single many group hy inv row edge hk hn cell new ins box cu hm nm
    ((cut v).mp hv).2 ca sub' ih hp base no rev hu (ord.trans u q p hu hq hp uq qp) pin he (real v hv) con
  refine ⟨r,hr,ord.trans r u q hr hu hq ru uq,cols,?_,?_⟩
  · intro x hx Y'₀ xy
    rcases (add x).mp hx with h|rfl
    · exact side_down ord hu hr ru (prev x h Y'₀ xy)
    exact (ff.1.2 _ Y' Y'₀ vy xy) ▸ pay
  intro y hy absent
  obtain_dep ⟨a,ha,ya⟩ := rest y hy (fun h => absent ((add y).mpr (.inl h)))
  refine ⟨a,ha,?_⟩
  intro x hx yx
  have dy := (cut y).mp hy
  have out : ¬ Agree_d M m v x := fun vx => absent ((add y).mpr
    (.inr (word_eq Z words dy.1 ((cut v).mp hv).1 yx vx)))
  exact keep x hx (link dy.2 (trim nm yx)) out a (ya x hx yx)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
