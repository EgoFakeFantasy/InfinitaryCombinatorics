import InfinitaryCombinatorics.PCF.Ladder

/-! A chain bounded along the fixed ladders stabilizes modulo the ideal.
The proof guesses a large set of stages at which the continuous prefix
suprema land on one ladder. Compare Abraham–Magidor, §2, Lemma 2.19. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {χ σ τ θ : Cardinal.{u}}

theorem strict_chain_size {X : Type u} [LinearOrder X] [WellFoundedLT X]
    (G : X → Set I) (hg : StrictMono G) : #X ≤ #I + 1 := by
  classical
  have step (x : X) : ∃ p : Option I, (∀ y, x < y → ∃ i ∈ G y, p = some i) ∧
      ∀ i ∈ G x, p ≠ some i := by
    by_cases h : (Ioi x).Nonempty
    · obtain ⟨y,hy,hm⟩ := wellFounded_lt.has_min (Ioi x) h
      obtain ⟨i,hi,hn⟩ := Set.not_subset.mp (hg hy).not_ge
      exact ⟨some i, fun z hz => ⟨i,hg.monotone (le_of_not_gt (hm z hz)) hi,rfl⟩,
        fun j hj he => hn ((Option.some.inj he).symm ▸ hj)⟩
    · exact ⟨none,fun y hy => (h ⟨y,hy⟩).elim,fun _ _ => nofun⟩
  choose p hp hn using step
  have ne (x y) (h : x < y) : p x ≠ p y := by
    obtain ⟨i,hi,he⟩ := hp x y h
    exact fun e => hn y i hi (e.symm.trans he)
  have hin : Function.Injective p := fun x y he =>
    le_antisymm (le_of_not_gt fun h => ne y x h he.symm)
      (le_of_not_gt fun h => ne x y h he)
  exact (mk_le_of_injective hin).trans_eq mk_option

def prefixUnion {X Y : Type u} [LinearOrder X] (B : Y → Set I) (H : Set X)
    (i : X) (v : ∀ j, j ≤ i → Y) : Set I :=
  {x | ∃ j, j ∈ H ∧ ∃ h : j ≤ i, x ∈ B (v j h)}

theorem stabilizes {J : Ideal I} (hχ : χ.IsRegular) (hσ : σ.IsRegular)
    (hτ : τ.IsRegular) (hθ : θ.IsRegular) (hi : #I + 1 < χ)
    (hcs : χ < σ) (hst : σ < τ) (hs : τ < θ)
    (B : Point θ → Set I) (hm : ∀ x y, x ≤ y → J.Small (· ∈ (B x \ B y : Set I)))
    (hL : ∀ δ, J.Small (fun i => (∃ x ∈ ladder τ δ, i ∈ B x) ∧ i ∉ B δ)) :
    ∃ α, ∀ β, J.Small (· ∈ (B β \ B α : Set I)) := by
  classical
  letI := point_nonempty hθ
  letI := point_nonempty hτ
  by_contra! hn
  choose bump hb using hn
  obtain ⟨H, hH⟩ := large_club_guess hχ hσ hτ hcs hst
  let X := Point τ
  let Y := Point θ
  have witness (G : Set I) : ∃ a, (∃ b, J.Small (· ∈ (G \ B b : Set I))) →
      J.Small (· ∈ (G \ B a : Set I)) := by
    by_cases h : ∃ b, J.Small (· ∈ (G \ B b : Set I))
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨Classical.choice (point_nonempty hθ),fun he => (h he).elim⟩
  choose pick hp using witness
  let cut (i : X) (v : ∀ j, j < i → Y) (k : X) := prefixUnion B (H k) i
    (fun j h => prior (i := j) fun l hl => v l (hl.trans_le h))
  have step (i : X) (v : ∀ j, j < i → Y) :
      ∃ t : Y, (∀ j h, v j h < t) ∧ prior v < t ∧ ∀ k, bump (pick (cut i v k)) < t := by
    obtain ⟨a,ha⟩ := strict_bound hθ ((initial_small i).trans hs)
      (fun j : Iio i => v j.val j.property)
    obtain ⟨b,hb'⟩ := strict_bound hθ ((mk_ord_toType _).trans_lt hs)
      (fun k => bump (pick (cut i v k)))
    letI := Cardinal.noMaxOrder hθ.aleph0_le
    obtain ⟨c,hc⟩ := exists_gt (prior v)
    exact ⟨max a (max b c), fun j h => (ha ⟨j,h⟩).trans_le (le_max_left _ _),
      hc.trans_le ((le_max_right _ _).trans (le_max_right _ _)),
      fun k => (hb' k).trans_le ((le_max_left _ _).trans (le_max_right _ _))⟩
  let z : X → Y := wellFounded_lt.fix fun i v => (step i v).choose
  have spec (i) : (∀ j < i, z j < z i) ∧ priorAt z i < z i ∧
      ∀ k, bump (pick (cut i (fun j _ => z j) k)) < z i := by
    have eq : z i = (step i (fun j _ => z j)).choose := WellFounded.fix_eq _ _ _
    rw [eq]
    exact (step i (fun j _ => z j)).choose_spec
  have hz : StrictMono z := fun _ j h => (spec j).1 _ h
  obtain ⟨δ,C,hc,hl⟩ := ladder_club hτ (hσ.aleph0_le.trans_lt hst) hθ hs z hz
    (fun i => (spec i).2.1)
  obtain ⟨k,hk,hsub⟩ := hH C hc
  let G (i : H k) := cut i.val (fun j _ => z j) k
  have hg (i : H k) : J.Small (· ∈ G i \ B (pick (G i))) := by
    apply hp
    refine ⟨δ,J.subset_small (hL δ) ?_⟩
    rintro x ⟨⟨j,hj,hji,hx⟩,hnx⟩
    exact ⟨⟨priorAt z j,hl j (hsub hj),hx⟩,hnx⟩
  have grow : StrictMono G := by
    intro i j hij
    refine lt_iff_le_not_ge.mpr ⟨?_, ?_⟩
    · rintro x ⟨l,hl,hli,hx⟩
      exact ⟨l,hl,hli.trans hij.le,hx⟩
    · intro h
      apply hb (pick (G i))
      have hle : bump (pick (G i)) ≤ priorAt z j.val :=
        ((spec i.val).2.2 k).le.trans (prior_le hz hij)
      apply J.subset_small (J.union_small (hm _ _ hle) (hg i))
      intro x hx
      by_cases hmem : x ∈ B (priorAt z j.val)
      · exact Or.inr ⟨h ⟨j.val,j.property,le_rfl,hmem⟩,hx.2⟩
      · exact Or.inl ⟨hx.1,hmem⟩
  exact hi.not_ge (hk.trans (strict_chain_size G grow))

end InfinitaryCombinatorics.PCF
