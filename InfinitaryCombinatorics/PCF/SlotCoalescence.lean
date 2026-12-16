import InfinitaryCombinatorics.PCF.SlotRealization

/-!
# The two chosen schedules agree under each genuine inner law and on all sums
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}
  {hd : δ.IsRegular} {hu : ℵ₀ < δ} {u₀ : SlotMenu G μ E a}
  {W : ULift.{u} ℕ → Ideal (CutFiber P)} {J : Ideal (ULift.{u} ℕ)}
  {s : ULift.{u} ℕ}

theorem SlotRealization.pair_eq (q : SlotRealization u₀ hd hu f m W)
    (s : ULift.{u} ℕ) :
    (W s).Eventually fun x => x.law.Eventually (fun j => f j = m x) := by
  exact (W s).eventually_mono
    (show (W s).Eventually (fun x => x.law.Eventually (u₀.sites s.down)) from q.trace s)
    fun x hx => x.law.eventually_mono hx fun j hj =>
      (q.graph j _ hj).trans (q.schedule x _ hx).symm

theorem SlotRealization.extension (q : SlotRealization u₀ hd hu f m W)
    (J : Ideal (ULift.{u} ℕ)) : (cutFiberIdeal P hd hu).Le (J.fubini W) :=
  fun _ hS => J.eventually_of_forall fun s => q.base s _ hS

theorem SlotRealization.push (q : SlotRealization u₀ hd hu f m W)
    (J : Ideal (ULift.{u} ℕ)) :
    ((J.fubini W).fubini CutFiber.law).pushforward (fun j => (j,f j+1)) =
      (J.fubini W).fubini (selectedRowLaw m) := by
  let K := J.fubini W
  have he : K.Eventually (fun x => x.law.Eventually (fun j => f j = m x)) :=
    J.eventually_of_forall q.pair_eq
  refine Ideal.ext fun A => ?_
  change K.Eventually (fun x => x.law.Small (fun j => A (j,f j+1))) ↔
    K.Eventually (fun x => x.law.Small (fun j => A (j,m x+1)))
  constructor
  · intro ht
    apply K.eventually_mono (K.eventually_and he ht)
    intro x hx
    apply x.law.subset_small (x.law.union_small hx.1 hx.2)
    intro j hj
    by_cases hh : f j = m x
    · exact Or.inr (by rw [hh]; exact hj)
    exact Or.inl hh
  intro ht
  apply K.eventually_mono (K.eventually_and he ht)
  intro x hx
  apply x.law.subset_small (x.law.union_small hx.1 hx.2)
  intro j hj
  by_cases hh : f j = m x
  · exact Or.inr (by rw [← hh]; exact hj)
  exact Or.inl hh

end InfinitaryCombinatorics.PCF
