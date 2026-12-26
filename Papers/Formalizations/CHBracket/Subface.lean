import Formalizations.CHBracket.Duo

/-!
# From an address triple to a synchronized refinement

Passing through a single point suffices for a finite requirement.
Use the same new ground box in the two tail refinements.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {Γ : Type} [LinearOrder Γ] {D : Λ → Type} [∀ i, Inhabited (D i)]
  {E : Γ → Type} [∀ i, Inhabited (E i)] {s t u : WithTop Γ}

namespace Family
open Plan
variable {n : ℕ} {S T : Finset Γ} {g : Guard Γ} {p q r : Family D E ⊤}
  {w v : Γ → Word n} {k : Γ}

def liftAddr (h : q ≤ p) (x : A Λ) (y : A Γ) := pull (tail_mono h x) y

theorem lift_cont (h : q ≤ p) :
    Continuous (fun z : A Λ × A Γ => liftAddr h z.1 z.2) := by
  refine joint_pull (p := p) ((tri_pull (base_mono h)).cont.comp continuous_fst) ?_
  simp only [Function.comp_apply,liftAddr,apply_pull]
  exact q.cont

theorem lift_comp (l : r ≤ q) (h : q ≤ p) (x y) :
    liftAddr (l.trans h) x y = liftAddr h (pull (base_mono l) x) (liftAddr l x y) := by
  apply (p.tail (pull (base_mono h) (pull (base_mono l) x))).chart.inj
  unfold liftAddr
  rw [apply_pull,apply_pull,← pull_comp (base_mono l) (base_mono h),apply_pull]

theorem subface (l : q ≤ p) {x y} (u : Fits S w (liftAddr l x y)) :
    ∃ N ∈ 𝓝 x, ∀ a : Full D, ∀ h : a ≤ q.base, (∀ z, pull h z ∈ N) →
      ∃ t ≤ q, t.base = a ∧ t ≤ p.part S w := by
  have h : {z : A Λ × A Γ | Fits S w (liftAddr l z.1 z.2)} ∈ 𝓝 (x,y) :=
    ((lift_cont l).tendsto (x,y)).eventually u.near
  obtain ⟨N,hN,B,hB,fits⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨T,m,hT⟩ := box hB
  let v (i : Γ) := clip m (y i)
  let z := q.part (T ∪ S) v
  have sub := q.part_le (T ∪ S) v
  refine ⟨N,hN,fun a ha hi => ⟨z.rebase ha,(rebase_le (p := z) ha).trans sub,rfl,?_⟩⟩
  have le := ((show z.rebase ha ≤ z from rebase_le (p := z) ha).trans sub).trans l
  refine ⟨show a ≤ p.base from ha.trans (base_mono l),fun b =>
    (Plan.part_iff (tail_mono le b) (fun _ e => .inr (Finset.mem_union_right _ e))).mpr ?_⟩
  intro c
  have e : liftAddr le b c = liftAddr l (pull ha b) (tag (T ∪ S) v c) := by
    unfold liftAddr
    apply (p.tail (pull (base_mono l) (pull ha b))).chart.inj
    rw [apply_pull,← pull_comp ha (base_mono l)]
    exact apply_pull (tail_mono le b) c
  rw [show pull (tail_mono le b) c = _ from e]
  exact fits (a := (pull ha b,tag (T ∪ S) v c)) ⟨hi b,hT _ fun i k =>
    tag_fits _ _ _ _ (Finset.mem_union_left _ k)⟩

theorem pull_eq {a b c : Full D} (e : a = b) (l : a ≤ c) (k : b ≤ c) (x) :
    pull l x = pull k x := c.chart.inj (by rw [apply_pull,apply_pull,e])

theorem pull_target {a b c : Full D} (e : b = c) (l : a ≤ b) (k : a ≤ c) (x) :
    pull l x = pull k x := by subst c; rfl

theorem refine_duo {U : Finset Λ} {a : Assignment U n} {b c : Assignment S n}
    {z : Sync D E ⊤} (l : z.left ≤ p) (k : z.right ≤ p) (x y t)
    (u : Fits U (full a) (pull (base_mono l) x))
    (v : Fits S (full b) (liftAddr l x y)) (w : Fits S (full c) (liftAddr k x t)) :
    ∃ r ≤ z, r ≤ p.duo a b c := by
  obtain ⟨B,hB,f⟩ := subface l v
  obtain ⟨C,hC,g⟩ := subface k w
  have e : {x | Fits U (full a) (pull (base_mono l) x)} ∈ 𝓝 x :=
    ((tri_pull _).cont.tendsto x).eventually u.near
  obtain ⟨r,j,incl,H⟩ := Plan.subbox (x := x) (le_refl z.left.base)
    (by rw [pull_id]; exact inter_mem e (inter_mem hB hC)) U
  have m : r ≤ z.right.base := j.trans_eq z.same
  have both (a') := H a'
  have lp := (Plan.part_iff (w := full a) (j.trans (base_mono l)) incl).mpr
    fun y => by rw [pull_comp j (base_mono l)]; exact (both y).1
  obtain ⟨q₁,h₁,e₁,l₁⟩ := f r j (fun y => (both y).2.1)
  obtain ⟨q₂,h₂,e₂,l₂⟩ := g r m (fun y => by rw [pull_target z.same.symm m j]; exact (both y).2.2)
  exact ⟨⟨q₁,q₂,e₁.trans e₂.symm⟩,⟨h₁,h₂⟩,⟨le_rebase (p := p.part S (full b))
    (p.base.part_le U (full a)) l₁ (e₁.le.trans lp),
    le_rebase (p := p.part S (full c)) (p.base.part_le U (full a)) l₂ (e₂.le.trans lp)⟩⟩

end Family

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
