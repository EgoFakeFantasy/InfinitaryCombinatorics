import InfinitaryCombinatorics.PCF.CutHeightLaw

/-!
# Choosing all barrier products on one increasing ladder

The product labels are selected, not assumed. The resulting
Fréchet trace is a genuine extension of the bounded-window
ideal, so all the original last-hit statements survive.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {U : Ideal (Point δ)} {m n : ℕ}

variable {hi : ∃ t, t < i}

theorem cutWindow.cof (hp : (cutWindow X i hi).IsProper) (hx : i ∈ StrictLimitPoints C)
    {g : Point δ → ℕ} (hd : HeightDiverges (cutWindow X i hi) g) :
    Order.cof (Iio i) = ℵ₀ := by
  letI : Nonempty (Iio i) := ⟨⟨hi.choose,hi.choose_spec⟩⟩
  letI : NoMaxOrder (Iio i) := ⟨fun y => by
    obtain ⟨z,_,hy,hz⟩ := hx.2 _ y.property
    exact ⟨⟨z,hz⟩,hy⟩⟩
  obtain ⟨t,ht,hh⟩ := countable hp hd
  let s (l : ℕ) : Iio i := ⟨t l,ht l⟩
  have hc : IsCofinal (range s) := by
    intro y
    obtain ⟨l,hl⟩ := hh y.val y.property
    exact ⟨s l,mem_range_self _,hl.le⟩
  exact le_antisymm ((Order.cof_le hc).trans
    (le_aleph0_iff_set_countable.mpr (countable_range _))) Order.aleph0_le_cof

theorem cutWindow.read_many (hp : (cutWindow X i hi).IsProper)
    {g : Point δ → ℕ} (hd : HeightDiverges (cutWindow X i hi) g)
    {Y : Type} [Countable Y] [Nonempty Y] (a : Y → Point δ → Cardinal.{u})
    (hr : ∀ y j, (a y j).IsRegular) (hw : ∀ y j, #(Point δ) < a y j) :
    ∃ (e : ℕ → Point δ) (b : Y → Cardinal.{u}), StrictMono e ∧ (∀ n, e n ∈ X) ∧
      let K := (Ideal.finiteSet ℕ).pushforward e
      (cutWindow X i hi).Le K ∧
      (∀ y, HasTrueCofinality (frame (a y) K) (length (b y))) ∧
      ∀ V : Ideal (Point δ), V.IsUltrafilterDual → K.Le V →
        ∀ y, HasTrueCofinality (frame (a y) V) (length (b y)) := by
  classical
  obtain ⟨P,hP⟩ := countable_presentation hp hd
  obtain ⟨V,hv,hl⟩ := exists_ultrafilterDual_ideal_extending _ hp
  have he : LawPositive (fun U => ∀ n, U.Eventually (P n)) X :=
    ⟨V,hv,(hP _).mp hl,hl _ ⟨hi.choose,hi.choose_spec,fun _ hj _ hn => hn hj⟩⟩
  have hn (U : Ideal (Point δ)) (_ : U.IsUltrafilterDual) (_ : U.Eventually X)
      (h : ∀ n, U.Eventually (P n)) : ∀ j, U ≠ Ideal.excludePoint j := by
    rintro j rfl
    exact (lt_irrefl _) ((Ideal.excludePoint_eventually_iff j (fun t => g j < g t)).mp
      ((hP _).mpr h _ (hd (g j))))
  obtain ⟨q,hq⟩ := exists_surjective_nat Y
  obtain ⟨e,b,hinc,hE,hp',ht,hv'⟩ :=
    simultaneous_frechet_minima he hn (a := a ∘ q) (fun n => hr (q n)) (fun n => hw (q n))
  choose z hz using hq
  refine ⟨e,b ∘ z,hinc,hE,(hP _).mpr hp',?_,?_⟩
  · intro y
    simpa only [Function.comp_apply,hz] using ht (z y)
  intro W hW hL y
  simpa only [Function.comp_apply,hz] using hv' W hW hL (z y)

theorem cutWindow.cofinal_ladder {e : ℕ → Point δ}
    (hl : (cutWindow X i hi).Le ((Ideal.finiteSet ℕ).pushforward e)) :
    ∀ j < i, ∃ n, j < e n := by
  intro j hj
  by_contra! hn
  have he : ((Ideal.finiteSet ℕ).pushforward e).Eventually fun t => j < t :=
    hl _ ⟨j,hj,fun _ _ ht he => he ht⟩
  exact Ideal.finiteSet_isProper.not_eventually_false
    ((Ideal.finiteSet ℕ).eventually_mono (P := fun n => j < e n) he
      fun n h => (hn n).not_gt h)

end InfinitaryCombinatorics.PCF
