import Formalizations.UniversalNull.PinTerminals
import Formalizations.UniversalNull.SideJoin

/-! Elimination of all splits on the selected cells of a product box.
This argument uses two internal finite inductions, first over terminal
pieces and then over tracks. No disintegration of a random name is used. -/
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

include enum onto hw py sys ord top names pool step big reg fam labels great fe index single many group hy inv row box cu in
theoremₛ reset_pins : ResetPins_d pairs w P K Q B R b Y U E := by
  obtainₛ V',pe := ⟪𝒫(E)⟫
  obtainₛ H',read := ⟪Z' ∈ V' | resetPins_sat_l(w,P,K,Q,B,R,b,Y,U,Z')⟫ using pairs
  refine finite_requirements Z hw fe pe read ?_ ?_
  · intro S' empty _ _ _ _ q hq qp side
    exact ⟨q,hq,qp,fun x h => (empty x h).elim,side⟩
  intro N c H _ hc reset ins
  by_cases old : M.mem c N
  · have eq := Z.1.eq_of_same_members H N (fun x => (ins x).trans
      ⟨fun h => h.elim id (fun e => e.symm ▸ old),Or.inl⟩)
    exact eq.symm ▸ reset
  intro i p hp base r hr rp side
  obtain_dep ⟨q,hq,qp,pins,same⟩ := reset i p hp (fun x hx => base x ((ins x).mpr (.inl hx))) r hr rp side
  apply Classical.byContradiction
  intro no
  obtainₛ j,cut := ⟪x ∈ P | x ∉ i⟫
  have rev : M.mem w j ↔ ¬ M.mem w i := (cut w).trans (and_iff_right ((py w).mpr fun _ h => h))
  obtain_dep ⟨_,_,ff⟩ := row.1
  obtain_dep ⟨O,_,co⟩ := ff.2.2 c hc
  obtain_dep ⟨k,hk,n,hn,d,_,cell⟩ := row.2.1 c O co
  obtain_dep ⟨_,l,hl,lev⟩ := (sys.2.1 q).mp hq
  obtain_dep ⟨m,hm,nm,lm⟩ := join_nat Z hw hn hl
  obtainₛ P₀,words := ⟪𝒫(m)⟫
  obtainₛ I,term := ⟪x ∈ P₀ | CantorMass.agree_sat_l(n,d,x)⟫
  obtain_dep ⟨C₀,σ,fg,ran,place,fc,cl,apart,un,ne⟩ := track_partition Z hw py fe index hc hk hm nm
    cell (fun u h => ((box u).mp h).2 c O co) cu words term
  obtain_dep ⟨u,hu,uq,all⟩ := pin_terminals Z enum onto hw py sys ord top names pool step reg fam
    labels great fe index single many group hy inv row co hk hn cell old ins box cu hm nm reset hp
    base no rev hq qp pins (level_mono lev lm) words term fg ran place
  have opp := side_join Z enum onto hw py ord top names step big reg hy hu fc cl apart all un ne
  exact iff_not_self ((same u hu uq).trans ((opp u hu (ord.refl u hu)).symm.trans rev))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
