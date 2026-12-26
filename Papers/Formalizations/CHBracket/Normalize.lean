import Formalizations.CHBracket.Neighborhood

/-!
# Thinning a continuous iterated embedding

Lipschitz control can be imposed separately in each fibre by spacing
the input digits sufficiently far apart. A compactness argument gives
the same modulus for every choice of the earlier addresses.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

namespace Tri

theorem modulus {f : A Λ → A Λ} (h : Tri f) (i : Λ) (n : ℕ) :
    ∃ m, ∀ x y, Prev i x y → Agree m (x i) (y i) → Agree n (f x i) (f y i) := by
  have near (x : A Λ) : {y | Agree n (f x i) (f y i)} ∈ 𝓝 x :=
    (((continuous_apply i).comp h.cont).tendsto x).eventually (Agree.nhds _ n)
  choose S k hk using fun x => box (near x)
  let B (x : A Λ) := {y | Fits (S x) (fun j => clip (k x) (x j)) y}
  have openAt (x : A Λ) : B x ∈ 𝓝 x :=
    Fits.near (show Fits (S x) (fun j => clip (k x) (x j)) x from fun _ _ => rfl)
  obtain ⟨T,_,cover⟩ := isCompact_univ.elim_nhds_subcover B (fun x _ => openAt x)
  obtain ⟨m,hm⟩ := Finite.exists_le (fun a : T => k a)
  refine ⟨m,fun x y e a => ?_⟩
  obtain ⟨z,hz,cell⟩ := mem_iUnion₂.mp (cover (mem_univ x))
  let t := Function.update x i (y i)
  have cut : Same i t y := by
    intro j l
    rcases l.eq_or_lt with rfl|lt
    · exact Function.update_self _ _ _
    exact (Function.update_of_ne lt.ne _ _).trans (e _ lt)
  have fits : t ∈ B z := by
    intro j hj
    by_cases eq : j = i
    · subst j
      exact (congrArg (clip _) (Function.update_self _ _ _)).trans
        ((a.shorten (hm ⟨z,hz⟩)).clip_eq.symm.trans (cell _ hj))
    exact (congrArg (clip _) (Function.update_of_ne eq _ _)).trans (cell _ hj)
  rw [← h.apply cut]
  exact (Agree.symm (hk z _ cell)).trans (hk z _ fits)

end Tri

namespace SpaceOut

def positions (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => m 0
  | n+1 => max (positions m n + 1) (m (n+1))

theorem increasing (m : ℕ → ℕ) : StrictMono (positions m) :=
  strictMono_nat_of_lt_succ fun k => Nat.lt_of_succ_le (le_max_left (positions m k + 1) (m (k+1)))

theorem late (m : ℕ → ℕ) (n : ℕ) : m n ≤ positions m n := by
  cases n with
  | zero => exact le_rfl
  | succ => exact le_max_right _ _

def spread (m : ℕ → ℕ) (x : X) : X :=
  Function.extend (positions m) x (fun _ => false)

theorem recover (m : ℕ → ℕ) (x : X) (n : ℕ) : spread m x (positions m n) = x n :=
  (increasing m).injective.extend_apply _ _ _

theorem inj (m : ℕ → ℕ) : Function.Injective (spread m) :=
  fun x y e => funext fun n => (recover m x n).symm.trans
    ((congrFun e (positions m n)).trans (recover m y n))

theorem cont (m : ℕ → ℕ) : Continuous (spread m) := by
  apply continuous_pi
  intro j
  by_cases e : j ∈ range (positions m)
  · obtain ⟨n,rfl⟩ := e
    simp only [recover]
    exact continuous_apply _
  simp only [spread,Function.extend_apply' _ _ _ e]
  exact continuous_const

theorem longer {n : ℕ} {x y : X} (m : ℕ → ℕ) (a : Agree n x y) :
    Agree (m n) (spread m x) (spread m y) := by
  intro i l
  by_cases e : i ∈ range (positions m)
  · obtain ⟨k,rfl⟩ := e
    rw [recover,recover]
    exact a _ ((increasing m).lt_iff_lt.mp (l.trans_le (late m n)))
  simp only [spread,Function.extend_apply' _ _ _ e]

end SpaceOut

theorem Tri.thin {f : A Λ → A Λ} (h : Tri f) {U : Set Λ}
    (fix : ∀ i ∉ U, ∀ x, f x i = x i) :
    ∃ g : A Λ → A Λ, ChartMap g ∧ (∀ i ∉ U, ∀ x, g x i = x i) ∧ range g ⊆ range f := by
  choose m control using h.modulus
  let t (x : A Λ) : A Λ := fun i => if i ∈ U then SpaceOut.spread (m i) (x i) else x i
  have tri : Tri t := by
    constructor
    · apply continuous_pi
      intro i
      by_cases e : i ∈ U
      · simp only [t,ite_eq_left e]
        exact (SpaceOut.cont _).comp (continuous_apply i)
      simp only [t,ite_eq_right e]
      exact continuous_apply i
    intro x y i
    constructor
    · intro e j l
      by_cases hj : j ∈ U
      · exact SpaceOut.inj (m j) (by simpa only [t,ite_eq_left hj] using e j l)
      simpa only [t,ite_eq_right hj] using e j l
    exact fun e j l => by simp [t,e j l]
  have outside (i : Λ) (hi : i ∉ U) (x : A Λ) : (f ∘ t) x i = x i :=
    (fix _ hi _).trans (ite_eq_right hi)
  refine ⟨f ∘ t,⟨h.comp tri,?_⟩,outside,fun _ ⟨x,e⟩ => ⟨t x,e⟩⟩
  intro x y i n prev a
  by_cases hi : i ∈ U
  · apply control i n _ _ (tri.prev.mpr prev)
    simp only [t,ite_eq_left hi]
    exact SpaceOut.longer _ a
  rwa [outside _ hi,outside _ hi]

theorem Plan.restrict_range (p : Full D) {f : A Λ → A Λ} (h : Tri f)
    {U : Set Λ} (small : U.Countable) (fix : ∀ i ∉ U, ∀ x, f x i = x i) :
    ∃ q, ∃ l : q ≤ p, range (pull l) ⊆ range f := by
  obtain ⟨g,hg,c,sub⟩ := h.thin fix
  have l := p.refine_le small (fun _ _ => WithTop.coe_lt_top _) hg c
  refine ⟨_,l,fun _ ⟨x,e⟩ => sub ⟨x,?_⟩⟩
  exact (p.chart.inj (apply_pull l x).symm).trans e

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
