import InfinitaryCombinatorics.PCF.JointIntervals

/-!
# Strict order between the original interior endpoints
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
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (n+1))}
  {F : Section (fun l => finStep (k l) (n+1))}

/-- A finite induction at one coordinate, not an intersection of all
positive-slot events. -/
theorem cut_band_lt {d : ℕ → Ordinal.{u}} {r t N : ℕ}
    (hh : ∀ u ≤ N, d u < d (u+1)) (hr : r < t) (ht : t ≤ N) : d r < d t := by
  induction t,hr using Nat.le_induction with
  | base => exact hh r ((Nat.le_succ _).trans ht)
  | succ z hz ih =>
    have h : z ≤ N := (Nat.le_succ _).trans ht
    exact (ih h).trans (hh z h)

theorem OrderedCutAssembly.endpoints
    (w : OrderedCutAssembly k S i R e x Z H q s F)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (r r' : ℕ) (hr : r < r') :
    (K.fubini (innerCutLaw x)).Eventually fun l =>
      jointCutOrdinal Z H q (l,r+1) < jointCutOrdinal Z H q (l,r'+1) ∧
      jointCutOrdinal Z H q (l,r'+1) < jointCutOrdinal Z H q (l,0) := by
  have hE : K.Eventually fun j => j ∈ range e :=
    he _ ((Ideal.finiteSet ℕ).eventually_of_forall mem_range_self)
  apply K.eventually_mono hE
  intro j hj
  have p := w.ordered j hj
  obtain ⟨z,_,_,hz⟩ := p.bounds
  let L := innerCutLaw x j
  apply L.eventually_mono (L.eventually_and (w.data.cells j hj)
    (L.eventually_and (p.data.sweep.1 r') hz))
  rintro l ⟨⟨hq,_⟩,ht,hl⟩
  have hstep (u) (hu : u ≤ H j l) : Z j u l < Z j (u+1) l := (hl u hu).2.2
  simp only [jointCutOrdinal,hq,min_eq_left (hr.trans ht).le,min_eq_left ht.le]
  exact ⟨cut_band_lt (d := fun u => Z j u l) hstep hr ht.le,
    cut_band_lt (d := fun u => Z j u l) hstep ht le_rfl⟩

end InfinitaryCombinatorics.PCF
