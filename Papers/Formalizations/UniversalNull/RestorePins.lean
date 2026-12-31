import Formalizations.UniversalNull.CellRestore
import Formalizations.UniversalNull.PinChange

/-! The reindexed opponent can be amalgamated with the running
condition. Prior pins stay constant and unprocessed terminal labels
are preserved literally, also for non-antisymmetric label orders. -/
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
variable {O' : M.Domain}
    (box : TrackBox_d M w P J Q U) (cu : Clopen_d M w P U)
    (hm : M.mem m w) (nm : M.MemberSubset n m) (dv : Agree_d M n d v)
    (subcell : KeyTube_d pairs w P k m v O') (sub : Subregion_d M w P J c U O' I)
    (hl : M.mem l w)
    (away : ∀ j A, ent j A Q → ∀ y, M.mem y A → ∀ x, M.mem x P → ¬ Unary_d pairs w l x y)
    (stay : ∀ j x, M.mem j w → M.mem x P → j ≠ l → (j = k → ¬ Agree_d M n d x) →
      Point_d M f j x j x)

include hw py sys labels great row edge hk hn cell new hm hl away stay in
theoremₛ restore_pins (hp : M.mem p B) (hs : M.mem s B)
    (vp : ConstantOn_d M P k m v p e) (base : ConstantOn_d M P k n d q e)
    (keep : ∀ j x, M.mem x P → (j = k → ¬ Agree_d M n d x) → ∀ y, lab p j x y → lab q j x y)
    (rq : ent r q R) (pins : Pins_d pairs w P K Q N r)
    (freshP : ∀ x, M.mem x P → lab p l x a) (freshR : ∀ x, M.mem x P → lab r l x a)
    (carry : Carries_d pairs w P f k m v k n d)
    (evac : ∀ x, M.mem x P → Agree_d M n d x → ¬ Agree_d M m v x → Point_d M f k x l x)
    (mv : Reindexed_d M w P f r s) :
    ∃ u, M.mem u B ∧ ent u p R ∧ ent u s R ∧ Pins_d pairs w P K Q N u ∧
      ∀ x, M.mem x P → Agree_d M n d x → ¬ Agree_d M m v x → ∀ y, lab p k x y → lab u k x y := by
  have fp := ((sys.2.1 p).mp hp).1
  have fs := ((sys.2.1 s).mp hs).1
  have ref := ((sys.2.2 r q).mp rq).2.2
  obtain_dep ⟨U,whole⟩ := tube Z P n d
  obtain_dep ⟨T,part⟩ := tube Z P m v
  obtainₛ I,cut := ⟪x ∈ U | x ∉ T⟫
  have ci := clopen_diff Z hw (clopen_tube hn whole) (clopen_tube hm part) cut
  have empty x (h : M.mem x I) : lab s k x a := by
    obtain ⟨hx,no⟩ := (cut x).mp h
    obtain ⟨xp,dx⟩ := (whole x).mp hx
    have key := evac x xp dx (fun h' => no ((part x).mpr ⟨xp,h'⟩))
    exact (mv k hk x xp l hl x xp key a).mpr (freshR x xp)
  have down : ∀ j, M.mem j w → ∀ x, M.mem x P → (j = k → ¬ M.mem x I) →
      ∀ t z, lab s j x t → lab p j x z → ent t z L := by
    intro j hj x hx out t z st pz
    by_cases eq : j = l
    · subst j
      rw [Forest.unique Z fp pz (freshP x hx)]
      exact great t (label_mem Z fs st)
    by_cases inA : j = k ∧ Agree_d M n d x
    · obtain ⟨jk,dx⟩ := inA
      subst j
      have vx : Agree_d M m v x := by
        apply Classical.byContradiction
        intro no
        exact out rfl ((cut x).mpr ⟨(whole x).mpr ⟨hx,dx⟩,fun h => no ((part x).mp h).2⟩)
      obtain_dep ⟨u,hu,ux⟩ := strip Z hw py vx
      obtain_dep ⟨y,hy,uy⟩ := attach Z hw py hn d u
      have xy := carry x hx y hy ⟨u,hu,ux,uy⟩
      have ry := (mv k hk x hx k hk y hy xy t).mp st
      rw [Forest.unique Z fp pz (vp x hx vx)]
      exact ref k hk y hy t e ry (base y hy uy.1)
    have ne : j = k → ¬ Agree_d M n d x := fun e ag => inA ⟨e,ag⟩
    have rx := (mv j hj x hx j hj x hx (stay j x hj hx eq ne) t).mp st
    exact ref j hj x hx t z rx (keep j x hx ne z pz)
  obtain_dep ⟨u,hu,up,us,put,idle⟩ := restore_labels Z hw sys labels great hk hp hs ci empty down
  have prev := moved_pins Z row edge cell new away stay pins mv
  refine ⟨u,hu,up,us,away_pin Z row edge cell new prev ?_,?_⟩
  · intro j x _ no
    exact idle j x fun e h => no e ((whole x).mp ((cut x).mp h).1).2
  intro x hx dx no
  exact put x ((cut x).mpr ⟨(whole x).mpr ⟨hx,dx⟩,fun h => no ((part x).mp h).2⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
