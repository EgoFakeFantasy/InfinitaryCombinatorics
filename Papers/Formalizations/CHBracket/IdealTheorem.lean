import Formalizations.CHBracket.LocalRead
import Formalizations.CHBracket.Reading

/-!
# The ideal theorem

This is a theorem in the ambient universe. It is separated from the
metamathematical question of constructing a model of the hypotheses.
The small-complete quotient need not be onto. Covering the cones of
the concrete mixed iteration suffices.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open Set Cardinal Forcing
noncomputable section

variable {P Q V C : Type} [Preorder P] [Preorder Q] {h : Measure V P}
  {W : Window Q P} {J : Chart Q}

theorem Trace.avoids (L : Trace h W J) (q : Q) (x : X) :
    Holds h (W.emb q) (fun j => (L.label j).1 ≠ x) := by
  refine W.holds fun r _ => ?_
  obtain ⟨y,hy,ne⟩ := J.away r x
  obtain ⟨n,diff⟩ := Function.ne_iff.mp ne
  obtain ⟨t,le,e⟩ := J.locate r _ hy (n+1)
  exact ⟨t,le,(L.inside _ _ _ e).mono fun _ a eq =>
    diff ((a.2.1 _ (Nat.lt_succ_self n)).trans (congrFun eq n))⟩

/-- The quotient already implies the failure of CH. -/
theorem Trace.large_continuum (L : Trace h W J) (H : SmallComplete h) (q : Q) :
    ℵ₁ < (𝔠 : Cardinal.{0}) := by
  by_contra! le
  have size : #X ≤ ℵ₁ := by
    simpa only [X,Sacks.Space,mk_arrow,mk_bool,mk_nat,lift_id,two_power_aleph0] using le
  obtain ⟨i,hi⟩ := (H size _ _ (L.avoids q)).witness
  exact hi (L.label i).1 rfl

def SmallSlalomCover : Prop :=
  ∃ pool : OmegaOne → TestPool.Net, ∀ g, ∃ i, TestPool.Captures (pool i) g

namespace Cubical
variable {Λ : Type} [LinearOrder Λ] [OrderBot Λ] [WellFoundedLT Λ] [Nontrivial Λ]
  {D : Λ → Type} [∀ i, Inhabited (D i)]

omit [WellFoundedLT Λ] in
theorem not_ch {h : Measure V (Full D)} (H : SmallComplete h) (cones : HasCones h) :
    ℵ₁ < (𝔠 : Cardinal.{0}) := by
  obtain ⟨i,hi⟩ := exists_ne (⊥ : Λ)
  let K := Coordinates.make {i} (countable_singleton i) (singleton_nonempty _)
    (mt mem_singleton_iff.mp hi.symm)
  let p : Full D := ⊤
  obtain ⟨L⟩ := K.trace cones p
  exact L.large_continuum H ⟨p,mem_Iic.mpr le_rfl⟩

variable [LinearOrder V] [Nonempty V] {h : Measure V (Full D)}

/-- All the product reading, simultaneous transfer, uncountable
recursion, and final selection are conclusions of this theorem. -/
theorem two_colors [Finite C] [Nonempty C]
    (H : SmallComplete h) (cones : HasCones h) (unbd : UnboundedAt h)
    (cover : SmallSlalomCover) : TwoBound V C ℵ₁ := by
  intro c
  obtain ⟨R,read⟩ := reader h
  obtain ⟨d,_⟩ := decisions (productColors h R c) ⊤
  obtain ⟨L⟩ := d.coords.trace cones d.root
  obtain ⟨f,locality⟩ := d.locality
  obtain ⟨pool,hpool⟩ := cover
  obtain ⟨_,freq⟩ := frequent_of_pool pool hpool
  have : Nonempty (Cone d.root) := ⟨⟨d.root,mem_Iic.mpr le_rfl⟩⟩
  exact L.two c d.coords.fair H unbd (covers_local d.root) (read d.root)
    (d.coords.first_sacks d.root) (d.coords.restricts d.root) (d.coords.rich d.root) locality freq

theorem finite_bound (H : SmallComplete h) (cones : HasCones h) (unbd : UnboundedAt h)
    (cover : SmallSlalomCover) : FiniteBound V := by
  intro d hd
  have : NeZero d := ⟨hd.ne'⟩
  exact two_colors H cones unbd cover

theorem ideal_theorem (size : #V = Order.succ ℵ₁) (H : SmallComplete h)
    (cones : HasCones h) (unbd : UnboundedAt h) (cover : SmallSlalomCover) :
    ℵ₁ < (𝔠 : Cardinal.{0}) ∧ FiniteBound V ∧
    BracketArrow.{0} (Order.succ ℵ₁) ℵ₁ ℵ₀ ∧ ¬ Question := by
  have larger := not_ch H cones
  have finite := finite_bound H cones unbd cover
  have pos := bracket_of_finite size finite
  exact ⟨larger,finite,pos,fun neg => neg larger.ne' pos⟩

/-- A single progression is absent on the same actual ℵ₁-sized set. -/
theorem omit_progression (H : SmallComplete h) (cones : HasCones h) (unbd : UnboundedAt h)
    (cover : SmallSlalomCover) (c : PairColoring V ℕ) :
    ∃ s : Set V, #s = ℵ₁ ∧ ∃ r : Fin 3, ∀ n : ℕ, c.Omits s (3 * n + r.val) :=
  omit_residue (two_colors H cones unbd cover) c

end Cubical
end
end InfinitaryCombinatorics.Formalizations.CHBracket
