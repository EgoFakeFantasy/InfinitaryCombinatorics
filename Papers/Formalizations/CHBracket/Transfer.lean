import Formalizations.CHBracket.Product

/-!
# Joint transfer, from a Boolean quotient to the colouring

A stitching operation is a property of the second forcing alone. It
involves neither a measure nor a colouring. The same reader works for
every finite palette and for every subsequent localization.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open Set Forcing
open scoped Classical
noncomputable section
variable {I P Q G V C : Type} [Preorder P] [Preorder Q] [LinearOrder I]

/-- The pure extension obtained by putting the realized restrictions
back together decides all leaf events. -/
def Stitches (S : System.{0} I) (i j : I) (W : Window Q (S.P j))
    (F : Fronts Q G) : Prop :=
  ∀ g q, ∃ a : S.P i, ∃ D : Shape S j (F.Face g) i a,
    (D.Leaves fun σ t => t = W.emb (F.atFace g σ q)) ∧
    ∀ b : F.Face g → S.BA j, (∃ y, D.Realizes (fun σ t => cone t ≤ b σ) y) →
      ∃ t, F.rule.pure g q t ∧ ∀ σ, cone (W.emb (F.atFace g σ t)) ≤ b σ

def CanRead (h : Measure V P) (R : Reader V P) (W : Window Q P)
    (F : Fronts Q G) : Prop :=
  ∀ g q r (b : F.Face g → V → Completion P),
    (∀ σ, cone (r,W.emb (F.atFace g σ q)) ≤ R (b σ)) →
    Holds h r (fun x => ∃ t, F.rule.pure g q t ∧
      ∀ σ, cone (W.emb (F.atFace g σ t)) ≤ b σ x)

theorem canRead_of_stitches {S : System.{0} I} {i j : I}
    [Subsingleton (S.P i)] [Nonempty (S.P i)] {h : Measure V (S.P j)}
    {ex : S.Exact} {onto : S.Onto} (T : (S.rowMarks h ex onto).Tower)
    {W : Window Q (S.P j)} {F : Fronts Q G} (stitch : Stitches S i j W F) :
    CanRead h (Shape.readMap h ex onto T j) W F := by
  intro g q r b l
  obtain ⟨a,D,leaves,paste⟩ := stitch g q
  have ready := leaves.mono (R' := fun σ t => cone (r,t) ≤ Shape.readMap h ex onto T j (b σ))
    fun σ _ e => e.symm ▸ l σ
  exact (D.transfer T r b ready).mono fun x e => paste (fun σ => b σ x) e

namespace Trace

variable {h : Measure V P} {W : Window Q P} {J : Chart Q} {F : Fronts Q G}
  {R : Reader V P} (L : Trace h W J) (c : PairColoring V C) [Finite C]

theorem transfer (H : SmallComplete h) (cover : F.Covers) (read : CanRead h R W F) :
    Transfers (L.data c H cover) (largeFilter h) ((productColors h R c).restrict W) := by
  intro g q E D x n good
  let b (σ : F.Face g) : V → Completion P :=
    if σ ∈ E then fun i => h {j | c.color i j ∈ D} else ⊤
  have main : ∀ᶠ i in largeFilter h, (L.active i ∧ Close n x (L.label i)) →
      ∃ t, F.rule.pure g q t ∧ ∀ σ, cone (W.emb (F.atFace g σ t)) ≤ b σ i := by
    apply large_imp
    intro p hp
    apply Holds.of_dense
    intro r lr
    have hr := hp.down lr
    obtain ⟨s,ls⟩ := L.refine _ (hr.mono fun _ e => e.1)
    have inside := L.reflected ((hr.down ls).mono fun _ e => e.2)
    refine ⟨W.emb s,ls,read g q _ b fun σ => ?_⟩
    by_cases e : σ ∈ E
    · rw [show b σ = fun i => h {j | c.color i j ∈ D} from ite_eq_left e]
      exact (product_test h R c W s _ D).mp (good σ e s inside)
    rw [show b σ = ⊤ from ite_eq_right e,map_top]
    exact le_top
  refine main.mono fun i hi act close => ?_
  obtain ⟨t,lt,ht⟩ := hi ⟨act,close⟩
  refine ⟨t,lt,fun σ hσ => L.palette c ?_⟩
  have v := ht σ
  rw [show b σ = fun i => h {j | c.color i j ∈ D} from ite_eq_left hσ] at v
  exact v

include L in
theorem two [LinearOrder V] [Nonempty V] [Nonempty Q] [WellFoundedLT I] [Countable I]
    {π : ℕ → I} (fair : Fair π) (H : SmallComplete h) (unbd : UnboundedAt h)
    (cover : F.Covers) (read : CanRead h R W F)
    (first : FirstSacks J) (restricts : CanRestrict π J)
    (rich : ∀ z n, ∃ q, J.inside q z n)
    {f : Z → Z → C} (locality : ((productColors h R c).restrict W).Local J f)
    {V₀ : OmegaOne → Tests} (freq : Frequent V₀) :
    ∃ s : Set V, Cardinal.mk s = Cardinal.aleph 1 ∧ ∃ a b, UsesTwo c s a b := by
  obtain ⟨K⟩ := closed_graph_family fair (ProductPartition.reads _ _ rich locality)
  obtain ⟨prepared⟩ := K.prepare H.common locality (L.transfer c H cover read)
    (L.reflects c H unbd cover) restricts freq
  exact prepared.two (L.select H first)

end Trace
end
end InfinitaryCombinatorics.Formalizations.CHBracket
