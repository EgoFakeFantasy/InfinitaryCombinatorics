import InfinitaryCombinatorics.PCF.LockedReturn

/-!
# Genuine high readings for the double Fréchet ideal itself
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

/-- The positive threshold and all readings are chosen before any
extension. Sums of nonprincipal ultra laws are not needed. -/
structure LockedReadings (k : Point δ → Cardinal.{u}) (i t : Point δ)
    (a R' : ℕ) (e f : ℕ → Point δ) (x : Point δ → ℕ → Point δ)
    (c d : ℕ → Cardinal.{u}) : Prop extends FullReturnProducts k e f x c d where
  terminal : omegaStep (omegaStep (k i)) < c 0
  late : ∀ l, finStep (k t) (a+l+1) ≤ c (a+l+1) ∧ omegaStep (k i) < c (a+l+1)
  excluded : ∀ r ≥ R', ∀ m, c (m+1) ≠ finStep (k i) (r+1)
  singular : (((Ideal.finiteSet ℕ).pushforward f).fubini (innerCutLaw x)).Eventually
    fun l => (k l).IsSingular

theorem ReturnedCutSpine.lock (w : ReturnedCutSpine k μ S T i t a R e x q B b)
    (h : CutRowData k μ G C) :
    ∃ R' f c d, LockedReadings k i t a R' e f x c d := by
  obtain ⟨f,c,d,z⟩ := w.thin h
  let J := (Ideal.finiteSet ℕ).pushforward f
  have hj : J.IsProper := Ideal.finiteSet_isProper.pushforward _
  have hq := w.split hj z.refinement
  obtain ⟨K,hk,he⟩ := exists_ultrafilterDual_ideal_extending _ hj
  have hh : ((Ideal.finiteSet ℕ).pushforward e).Le K := fun X hx => he _ (z.refinement X hx)
  have hl : (J.fubini (innerCutLaw x)).Le (K.fubini (innerCutLaw x)) :=
    fun _ hx => he _ hx
  have ht (n) := (z.extension h.aleph hq (w.split hk.1 hh).proper_flat hl n).1
  obtain ⟨τ,hτ,_,_,hv⟩ := w.terminal hk hh
  have hlate (l) : finStep (k t) (a+l+1) ≤ c (a+l+1) ∧
      omegaStep (k i) < c (a+l+1) := by
    have hw := w.flat_high (n := l) hk hh (ht (a+l+1))
    exact ⟨(w.self.lower l).trans hw,
      ((lt_finStep_succ _ _).trans_le (w.self.late l).1).trans_le hw⟩
  obtain ⟨R',ho⟩ := early_flat_omission k i (J.fubini (innerCutLaw x)) a
  refine ⟨R',f,c,d,z,hτ.trans_eq (unique_tcf _ hv (ht 0)),hlate,?_,?_⟩
  · intro r hr m hm
    by_cases hma : m ≤ a
    · exact ho r hr m hma (hm ▸ z.flat (m+1))
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hma)
    exact (finStep_lt_omegaStep (k i) (r+1)).not_ge
      ((hlate l).2.le.trans_eq hm)
  change J.Eventually fun j => (innerCutLaw x j).Eventually fun l => (k l).IsSingular
  apply J.eventually_mono hq.large
  intro j hj'
  obtain ⟨u,d,p⟩ := w.layers j hj'
  exact (Ideal.finiteSet ℕ).eventually_of_forall p.singular

end InfinitaryCombinatorics.PCF
