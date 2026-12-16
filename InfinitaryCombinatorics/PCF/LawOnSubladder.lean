import InfinitaryCombinatorics.PCF.AllHighReturn
import InfinitaryCombinatorics.PCF.FrechetMinima
import InfinitaryCombinatorics.PCF.ReaderReflection

/-!
# Fréchet minima on a subsequence of a given strictly increasing ladder
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1))}
  {Y : Point τ → Section D}
  {F : Point τ → Section (fun l => finStep (k l) (a+n+1))}
  {α : Point τ} {z : Section D} {g' : Point δ → Ordinal.{u}} {r l : ℕ}
  {d' : ℕ → Cardinal.{u}} {L' : ℕ → Point δ → Cardinal.{u}}
  {J : Ideal (Point δ)}

/-- Choose the values only after the ladder is given. No restriction
on the number of smaller possible values of a product. -/
theorem thin_return_ladder {I : Type u} [LinearOrder I] [WellFoundedLT I]
    {X : Type} [Countable X] [Nonempty X] {z : ℕ → I}
    (hm : StrictMono z) {A : X → I → Cardinal.{u}}
    (hr : ∀ n j, (A n j).IsRegular) (hp : ∀ n j, #I < A n j) :
    ∃ (f : ℕ → I) (c : X → Cardinal.{u}), StrictMono f ∧ (∀ m, f m ∈ range z) ∧
      ((Ideal.finiteSet ℕ).pushforward z).Le ((Ideal.finiteSet ℕ).pushforward f) ∧
      ∀ n, HasTrueCofinality (frame (A n) ((Ideal.finiteSet ℕ).pushforward f))
        (length (c n)) := by
  classical
  let J := (Ideal.finiteSet ℕ).pushforward z
  let P (n : ℕ) (j : I) := z n < j
  have ht (n) : J.Eventually (P n) := by
    apply (Ideal.finiteSet_small_iff _).mpr
    exact (finite_lt_nat (n+1)).subset fun m h => Nat.lt_succ_of_le
      (le_of_not_gt fun h' => h (hm h'))
  have hs : J.Eventually (range z) :=
    (Ideal.finiteSet ℕ).eventually_of_forall (fun m => mem_range_self m)
  obtain ⟨U,hU,he⟩ := exists_ultrafilterDual_ideal_extending J
    (Ideal.finiteSet_isProper.pushforward _)
  have hw : LawPositive (fun V => ∀ n, V.Eventually (P n)) (range z) :=
    ⟨U,hU,fun n => he _ (ht n),he _ hs⟩
  have hn (V : Ideal I) (_ : V.IsUltrafilterDual) (hz : V.Eventually (range z))
      (hh : ∀ n, V.Eventually (P n)) (j) : V ≠ Ideal.excludePoint j := by
    rintro rfl
    obtain ⟨n,rfl⟩ : j ∈ range z := not_not.mp hz
    exact hh n (lt_irrefl _)
  obtain ⟨v,hv⟩ := exists_surjective_nat X
  obtain ⟨f,b,hf,hz,_,hb,_⟩ := simultaneous_frechet_minima hw hn
    (fun n => hr (v n)) (fun n => hp (v n))
  choose p hq using hv
  refine ⟨f,b ∘ p,hf,hz,?_,fun n => ?_⟩
  · intro Y hY
    have ht' := ((Ideal.finiteSet_small_iff _).mp hY).image z
    apply (Ideal.finiteSet_small_iff _).mpr
    apply (ht'.preimage hf.injective.injOn).subset
    intro m hm'
    obtain ⟨l,hl⟩ := hz m
    exact ⟨l,show Y (z l) from hl.symm ▸ hm',hl⟩
  simpa only [hq,Function.comp_apply] using hb (p n)

end InfinitaryCombinatorics.PCF
