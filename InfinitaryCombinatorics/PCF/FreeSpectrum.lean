import InfinitaryCombinatorics.PCF.CompleteProjection
import InfinitaryCombinatorics.PCF.SmoothTails
import InfinitaryCombinatorics.PCF.ClubGuess

/-!
# No long free sequence in a progressive spectrum

Abraham–Magidor, *Cardinal Arithmetic*, Theorem 6.4. We thin the family
of rows by simultaneous comparison on their respective supports. The
obstruction is applied only after this thinning; its two witnesses still
participate in the original adaptive run.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {δ η κ : Cardinal.{u}}

/-- In a high product, a small subfamily of at most |I| rows already
has a spectrum dominating all the rows. Rows need not be distinct. -/
theorem spectrum_thinning_high (hr : ∀ i, (a i).IsRegular) (hp : ∀ x, Possible a (b x))
    (hd : δ.IsRegular) (hu : ℵ₁ < δ) (hi : #I < δ) (ha : ∀ i, δ < a i) (hx : #X < δ) :
    ∃ S : Set X, #S ≤ #I ∧ ∀ x, ∃ ν ≥ b x, Possible (fun y : S => b y.val) ν := by
  classical
  have hb (x) := (hp x).1
  have hX (x) : δ < b x := by
    obtain ⟨i,h⟩ := (hp x).lower hr
    exact (ha i).trans_le h
  choose U hu' ht using fun x => (hp x).2
  choose f hf hco using fun x =>
    (tcf_iff_strict_sequence hr (hu' x).isProper (hb x)).mp (ht x)
  choose r hRank using fun (g : Section a) x => hco x g
  let rank (g : Section a) : Section b := r g
  obtain ⟨e,he⟩ := adaptive_envelope hr hb hd hu hi ha hX rank f
  let C (_ : List (Section a × Section b)) : Set X := univ
  by_contra! hn
  have op (v : ℕ → Section a × Section b) :
      ∃ (F : Section a) (G : Section b → Section b),
        (∀ n x, rank (v n).1 x < (v n).2 x) →
        ∀ (c : Section a) (w : Point δ → Section b) (q : Section b),
          (∀ x, ContinuousCut (fun t => w t x) (q x)) →
          (∀ i, F i < c i) → (∃ t₀, ∀ t ≥ t₀, ∀ x, G (w t) x < q x) →
          ¬ ∀ n, ∀ x ∈ C (pastPairs v n), ∀ i,
            (v n).1 i < f x ((v n).2 x) i → c i ≤ e x (q x) i := by
    by_cases hv : ∀ n x, rank (v n).1 x < (v n).2 x
    · let D (x : X) : Set I := {i | (v 0).1 i < f x ((v 0).2 x) i}
      let T := ⋃ x, D x
      choose p hD using fun i : T => mem_iUnion.mp i.property
      let S := range p
      obtain ⟨x,hx'⟩ := hn S (mk_range_le.trans (mk_set_le _))
      have hpos : ¬ (U x).Small (· ∈ (D x)) := by
        have h := (U x).eventually_and (hRank (v 0).1 x) (hf x (hv 0 x))
        exact fun hs => (hu' x).not_small_and_compl_small (· ∈ (D x))
          ⟨hs,(U x).eventually_mono h (fun _ h' => h'.1.trans h'.2)⟩
      have hp' := (possible_restrict_iff hr (D x)).mpr ⟨U x,hu' x,hpos,ht x⟩
      let d (i : D x) : T := ⟨i.val,mem_iUnion.mpr ⟨x,i.property⟩⟩
      let p' (i : D x) : S := ⟨p (d i),mem_range_self _⟩
      obtain ⟨F,G,h⟩ := cut_obstruction (a := fun i : D x => a i.val) (fun i => hr i.val)
        ((completePossible_aleph0_iff (a := fun i : D x => a i.val) (fun i => hr i.val)).mpr hp') hb hd hX
        (fun y t i => e y t i.val) ((mk_set_le S).trans_lt hx)
        (fun ν hh => lt_of_not_ge fun hle => hx' ν hle (hh.possible (fun y => hb y.val))) p'
      let F' : Section a := fun i => if h : i ∈ D x then F ⟨i,h⟩ else (v 0).1 i
      refine ⟨F',G,fun _ c w q hq hF hG hcmp => h (fun i => c i.val) w q hq ?_ hG ?_⟩
      · intro i
        simpa only [F',dif_pos i.property] using hF i.val
      exact fun i => hcmp 0 (p (d i)) (mem_univ _) i.val (hD (d i))
    exact ⟨(v 0).1,id,fun h => (hv h).elim⟩
  choose F G h using op
  obtain ⟨v,c,w,q,hq,hv,hcmp,hF,hG⟩ := he C (fun _ => (mk_set_le _).trans_lt hx) F G
  exact h v hv c w q hq hF hG hcmp

/-- Abraham–Magidor 6.4, in indexed form. At a stage of any proposed
sequence of κ⁺ possible cofinalities, the preceding spectrum already
reaches or exceeds the current label. In particular the sequence need
not be given together with a proof of strict monotonicity. -/
theorem spectrum_no_long_free (hκ : ℵ₀ ≤ κ) (hi : #I ≤ κ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i)
    {b : Point (Order.succ κ) → Cardinal.{u}} (hb : ∀ x, Possible a (b x)) :
    ∃ x, ∃ ν ≥ b x, OnSupport b (Iio x) ν := by
  classical
  let η := Order.succ κ
  let δ := Order.succ η
  have hs : κ < η := Order.lt_succ _
  have hd : η < δ := Order.lt_succ _
  have hη : η.IsRegular := isRegular_succ hκ
  have hu : ℵ₁ < δ := (show ℵ₁ ≤ η by
    rw [← succ_aleph0]
    exact Order.succ_le_succ hκ).trans_lt hd
  let T := {i | δ < a i}
  let H : Set (Point η) := {x | δ < b x}
  have hT : #T ≤ κ := (mk_set_le T).trans hi
  have hb' (x : H) : Possible (fun i : T => a i.val) (b x.val) := by
    apply (hb x.val).on_compl_small hr
    have hl (ν) (hν : ν ∈ ({η,δ} : Set Cardinal.{u})) : ν < b x.val := by
      rcases hν with rfl | h
      · exact hd.trans x.property
      exact (mem_singleton_iff.mp h).le.trans_lt x.property
    apply (belowIdeal a _).subset_small
      (finite_values_small hr (fun i => hi.trans_lt (hp i)) ((finite_singleton δ).insert η) hl)
    intro i h
    have hle : a i ≤ δ := le_of_not_gt h
    rcases hle.eq_or_lt with h'|h'
    · exact Or.inr (mem_singleton_iff.mpr h')
    exact Or.inl (le_antisymm (Order.le_of_lt_succ h') (Order.succ_le_of_lt (hp i)))
  have hH : #H < δ := (mk_set_le H).trans_lt ((mk_ord_toType η).trans_lt hd)
  obtain ⟨S,hS,hdom⟩ := spectrum_thinning_high (a := fun i : T => a i.val)
    (b := fun x : H => b x.val) (fun i => hr i.val) hb' (isRegular_succ hη.aleph0_le)
    hu (hT.trans_lt (hs.trans hd)) (fun i => i.property) hH
  have hsmall := hS.trans (hT.trans_lt hs).le
  obtain ⟨x,hx⟩ := strict_bound hη (hS.trans_lt (hT.trans_lt hs)) (fun y : S => y.val.val)
  have hr' (y) := (hb y).1
  by_contra! hn
  have hm : StrictMono b := by
    intro i j hij
    apply lt_of_not_ge
    intro h
    exact hn j (b i) h ((completeOn_aleph0_iff hr').mp
      (CompleteOn.coordinate hr' (show i ∈ Iio j from hij)))
  letI := Cardinal.noMaxOrder hη.aleph0_le
  obtain ⟨y,hy⟩ := exists_gt x
  obtain ⟨z,hz⟩ := exists_gt y
  obtain ⟨i,hbi⟩ := (hb x).lower hr
  have hbx : η ≤ b x := Order.succ_le_of_lt ((hp i).trans_le hbi)
  have hbz : δ < b z := (Order.succ_le_of_lt (hbx.trans_lt (hm hy))).trans_lt (hm hz)
  obtain ⟨ν,hν,h⟩ := hdom ⟨z,hbz⟩
  have h' := (possible_restrict_iff (a := b ∘ (Subtype.val : H → Point η))
    (fun t => hr' t.val) S).mp h
  have h'' := (onSupport_image_local (Subtype.val : H → Point η) hr' S
    (fun t _ => hsmall.trans_lt (hd.trans t.property))).mpr h'
  apply hn z ν hν
  apply h''.mono
  rintro _ ⟨t,ht,rfl⟩
  exact (hx ⟨t,ht⟩).trans (hy.trans hz)

end InfinitaryCombinatorics.PCF
