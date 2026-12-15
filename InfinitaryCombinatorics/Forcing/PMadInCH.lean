import InfinitaryCombinatorics.Forcing.PMadInAvoidance

/-!
# Avoiding a list of ideals under CH

BGHR §4.2, Corollary 33(2). At an old stage the proposed map may have
failed already. In that case keep the original witness, without assuming
finite fibres or that the family covers the entire base.
-/

namespace InfinitaryCombinatorics.Forcing.PMadIn
open Set MADTheory SetIdeal Cardinal

variable {I J : SetIdeal ℕ} {A : Set (Set ℕ)}

def Test {ι : Type} (T : ι → SetIdeal ℕ) :
    (Set ℕ ⊕ (ι × (ℕ → ℕ))) → Set (Set ℕ) → Prop :=
  Sum.elim (fun s D => s.Infinite → ∃ a ∈ D, (s ∩ a).Infinite)
    (fun x D => ¬ KatetovMap (generatedIdeal D) (T x.1) x.2)

theorem respond {ι : Type} (T : ι → SetIdeal ℕ) (ht : Tall J)
    (good : ∀ i, Admissible (T i) ∧ AllTracesWeakP (T i) ∧ ¬ Katetov J (T i))
    (p : Condition J) (t : Set ℕ ⊕ (ι × (ℕ → ℕ))) :
    ∃ b, J.Small (· ∈ b) ∧ ADFamily (insert b p.val.fam) ∧
      ∀ D, insert b p.val.fam ⊆ D → Test T t D := by
  have skip (done : ∀ D, p.val.fam ⊆ D → Test T t D) :
      ∃ b, J.Small (· ∈ b) ∧ ADFamily (insert b p.val.fam) ∧
        ∀ D, insert b p.val.fam ⊆ D → Test T t D := by
    obtain ⟨b,m⟩ := p.val.ad.1.nonempty
    refine ⟨b,p.property _ m,?_⟩
    exact ⟨ADFamily.mono p.val.ad.2 (insert_subset m Subset.rfl),
      fun _ h => done _ ((subset_insert _ _).trans h)⟩
  rcases t with s|⟨i,f⟩
  · rcases s.finite_or_infinite with fin|inf
    · exact skip fun _ _ l => (l fin).elim
    by_cases h : s ∈ Orthogonal p.val.fam
    · obtain ⟨b,sub,live,sm⟩ := ht s inf
      have orth : b ∈ Orthogonal p.val.fam := fun _ m =>
        (h _ m).subset (inter_subset_inter_left _ sub)
      exact ⟨b,sm,ad_insert_orthogonal p.val.ad.2 live orth,fun _ l _ =>
        ⟨b,l (mem_insert _ _),live.mono (subset_inter sub Subset.rfl)⟩⟩
    apply skip
    intro D l _
    by_contra no
    exact h fun a m => by_contra fun hit => no ⟨a,l m,hit⟩
  by_cases mf : KatetovMap (generatedIdeal p.val.fam) (T i) f
  · obtain ⟨hi,h,bad⟩ := good i
    obtain ⟨b,sm,orth,live,hit⟩ := h.escape hi p.val.count mf (fun k => bad ⟨f,k⟩)
    exact ⟨b,sm,ad_insert_orthogonal p.val.ad.2 live orth,
      fun _ l k => hit (k b (inIdeal_of_mem (l (mem_insert _ _))))⟩
  exact skip fun _ l k => mf fun _ m => k _ (ideal_grow l m)

/-- Up to continuum many targets on ℕ; the source ideal varies during
the construction, but J itself and the prescribed seed never change. -/
theorem list_ch {ι : Type} (T : ι → SetIdeal ℕ) (size : #ι ≤ 𝔠)
    (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (ht : Tall J)
    (good : ∀ i, Admissible (T i) ∧ AllTracesWeakP (T i) ∧ ¬ Katetov J (T i))
    (ha : R0.AlmostDisjoint A) (hs : SmallFamily J A) (hc : A.Countable) :
    ∃ D, A ⊆ D ∧ MAD D ∧ SmallFamily J D ∧
      ∀ i, ¬ Katetov (generatedIdeal D) (T i) := by
  let L := Set ℕ ⊕ (ι × (ℕ → ℕ))
  have len : #L ≤ 𝔠 := by
    simp only [L,mk_sum,mk_prod,lift_id,mk_set,mk_arrow,mk_nat,two_power_aleph0,
      aleph0_power_aleph0,add_eq_max aleph0_le_continuum]
    exact max_le le_rfl ((mul_le_mul_left size _).trans_eq
      ((mul_eq_max aleph0_le_continuum aleph0_le_continuum).trans (max_self _)))
  let R (a _ : Set ℕ) := J.Small (· ∈ a)
  have goodFam (B : Set (Set ℕ)) (inf : B.Infinite) (pair : B.Pairwise R) :
      SmallFamily J B := by
    intro a m
    by_contra e
    exact inf ((finite_singleton a).subset fun b u =>
      show b = a from by_contra fun ne => e (pair m u (fun eq => ne eq.symm)))
  have step (t : L) (B : Set (Set ℕ)) (ad : R0.AlmostDisjoint B)
      (pair : B.Pairwise R) (l : #B < 𝔠) :
      ∃ b, (ADFamily (insert b B) ∧ (insert b B).Pairwise R) ∧
        ∀ D, insert b B ⊆ D → Test T t D := by
    have count : B.Countable := le_aleph0_iff_set_countable.mp
      (lt_aleph_one_iff.mp (l.trans_eq ch))
    have s := goodFam B ad.1 pair
    let p : Condition J := ⟨⟨B,ad,count⟩,s⟩
    obtain ⟨b,sm,h,w⟩ := respond T ht good p t
    refine ⟨b,⟨h,?_⟩,w⟩
    rintro x (rfl|m) _ _ _
    · exact sm
    exact s _ m
  obtain ⟨D,sub,ad,pair,done⟩ := run_ad_pair len (Test T) ha
    ((le_aleph0_iff_set_countable.mpr hc).trans_lt aleph0_lt_continuum)
    R (fun _ m _ _ _ => hs _ m) step
  refine ⟨D,sub,⟨ad,fun s => done (.inl s)⟩,goodFam D ad.1 pair,?_⟩
  rintro i ⟨f,red⟩
  exact done (.inr (i,f)) red

theorem extend_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (hj : Admissible J)
    (ht : Tall J) (hi : Admissible I) (h : NowhereSS I) (bad : ¬ Katetov J I)
    (ha : ADFamily A) (hs : SmallFamily J A) (hc : A.Countable) :
    ∃ D, A ⊆ D ∧ MAD D ∧ SmallFamily J D ∧ ¬ Katetov (generatedIdeal D) I := by
  obtain ⟨p,l⟩ := seed hj ht ha hs hc
  obtain ⟨D,m,ad,s,ok⟩ := list_ch (fun _ : ℕ => I) (mk_nat.trans_le aleph0_le_continuum)
    ch ht (fun _ => ⟨hi,h.traces,bad⟩) p.val.ad p.property p.val.count
  exact ⟨D,l.trans m,ad,s,ok 0⟩

end InfinitaryCombinatorics.Forcing.PMadIn
