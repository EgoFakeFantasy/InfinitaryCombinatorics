import InfinitaryCombinatorics.PCF.AdaptiveLadders
import InfinitaryCombinatorics.PCF.CompleteSpectrum
import InfinitaryCombinatorics.PCF.GammaNoHoles
import InfinitaryCombinatorics.PCF.Bounds

/-!
# Complete cofinalities from adaptive projections

We use a product over the small set of selected labels. The comparison
with the original product is along a projection fixed by the comparisons,
not along an independent choice of new generators.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {δ σ τ κ : Cardinal.{u}}

/-- If all complete cofinalities on a small set S fall short of τ, a
fixed projection into S admits a pair of operations obstructing a
coordinatewise lift of the two final cuts along that projection. -/
theorem cut_obstruction (hr : ∀ i, (a i).IsRegular) (ht : CompletePossible a σ τ)
    (hb : ∀ x, (b x).IsRegular) (hd : δ.IsRegular) (hX : ∀ x, δ < b x)
    (e : ∀ x, Point (b x) → Section a) {S : Set X} (hs : #S < δ)
    (hl : ∀ ν, CompletePossible (fun x : S => b x.val) σ ν → ν < τ) (p : I → S) :
    ∃ (F : Section a) (G : Section b → Section b),
      ∀ (c : Section a) (w : Point δ → Section b) (q : Section b),
        (∀ x, ContinuousCut (fun t => w t x) (q x)) →
        (∀ i, F i < c i) → (∃ t₀, ∀ t ≥ t₀, ∀ x, G (w t) x < q x) →
        ¬ ∀ i, c i ≤ e (p i).val (q (p i).val) i := by
  classical
  obtain ⟨hτ,J,hj,hc,htcf⟩ := ht
  let d (x : S) := b x.val
  let K := J.pushforward p
  have hd' (x : S) : (d x).IsRegular := hb _
  have hp (x : S) : #S < d x := hs.trans (hX _)
  have hk : ¬ K.Small (· ∈ (univ : Set S)) := hj.pushforward p
  obtain ⟨T,ν,_,hT,hν,_,⟨s⟩⟩ := local_pcf hd' hp hk
  have ht' := (K.localize_isProper_iff (· ∈ T)).mpr hT
  have hv : CompletePossible d σ ν := ⟨hν,_,ht',complete_localize
    (complete_pushforward hc p) T,tcf_of_scale d hν (s.toScale ht')⟩
  obtain ⟨x,hx⟩ := (hv.possible hd').lower hd'
  obtain ⟨g,G,hg⟩ := read_continuous_cut hd hs hν ((hX _).trans_le hx) s
  let f (z : Point ν) : Section a := fun i => e (p i).val (g z (p i)) i
  obtain ⟨F,hF⟩ := directed_of_tcf hr hτ htcf le_rfl (Point ν)
    ((mk_ord_toType ν).trans_lt (hl ν hv)) f
  let ext (v : Section b) (x : X) := if h : x ∈ S then G (fun y => v y.val) ⟨x,h⟩ else v x
  refine ⟨F,ext,?_⟩
  rintro c w q hq hFc ⟨t₀,hcl⟩ he
  have hw (t) (h : t ≥ t₀) (x : S) :
      G (fun y => w t y.val) x < q x.val := by
    simpa only [ext,dif_pos x.property] using hcl t h x.val
  obtain ⟨z,hz⟩ := hg (fun t x => w t x.val) (fun x => q x.val)
    (fun x => hq x.val) ⟨t₀,hw⟩
  apply hT
  apply J.subset_small (J.union_small hz (hF z))
  intro i hi
  by_cases h : g z (p i) = q (p i).val
  · right
    intro h'
    have hle : f z i ≤ (F : Section a) i := h'.1
    have heq : f z i = e (p i).val (q (p i).val) i := by simp only [f,h]
    exact (hFc i).not_ge ((he i).trans (heq.ge.trans hle))
  · exact Or.inl ⟨h,hi⟩

/-- Rows visited over all finite initial segments of a run. -/
def visited {Y : Type u} (C : List Y → Set X) (v : ℕ → Y) : Set X :=
  ⋃ n, C (pastPairs v n)

private theorem visited_eq_iUnion_lift {Y : Type u} (C : List Y → Set X) (v : ℕ → Y) :
    visited C v = ⋃ n : ULift.{u} ℕ, C (pastPairs v n.down) := by
  ext x
  exact ⟨fun hx => by
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨n⟩,hn⟩,fun hx => by
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n.down,hn⟩⟩

theorem visited_size {Y : Type u} (C : List Y → Set X) (v : ℕ → Y)
    (hκ : ℵ₀ ≤ κ) (hc : ∀ l, #(C l) ≤ κ) : #(visited C v) ≤ κ := by
  rw [visited_eq_iUnion_lift]
  exact union_size hκ
    (by simpa only [mk_uLift,mk_nat,lift_aleph0] using hκ) (fun _ => hc _)

/-- One adaptive run works simultaneously for every original support,
every completeness and every represented cofinality. The support and
the comparison rows can be chosen after seeing the entire run. -/
theorem simultaneous_projection_on (hr : ∀ i, (a i).IsRegular)
    (hb : ∀ x, (b x).IsRegular) (hd : δ.IsRegular) (hu : ℵ₁ < δ) (hi : #I < δ)
    (ha : ∀ i, δ < a i) (hX : ∀ x, δ < b x)
    (rank : Section a → Section b) (f : ∀ x, Point (b x) → Section a)
    (C : List (Section a × Section b) → Set X) (hc : ∀ l, #(C l) < δ) :
    ∃ v : ℕ → Section a × Section b, (∀ n x, rank (v n).1 x < (v n).2 x) ∧
      ∀ D ⊆ visited C v, ∀ (T : Set I) (ρ θ : Cardinal.{u}), CompleteOn a T ρ θ →
        (∀ i : T, ∃ n, ∃ x ∈ C (pastPairs v n), x ∈ D ∧
          (v n).1 i.val < f x ((v n).2 x) i.val) →
        ∃ ν ≥ θ, CompletePossible (fun x : D => b x.val) ρ ν := by
  classical
  obtain ⟨e,he⟩ := adaptive_envelope hr hb hd hu hi ha hX rank f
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
    · have hsmall : #(visited C v) < δ := by
        rw [visited_eq_iUnion_lift]
        exact mk_iUnion_le_sum_mk.trans_lt (sum_lt_of_isRegular hd
          (by simpa only [mk_uLift,mk_nat,lift_aleph0] using aleph0_lt_aleph_one.trans hu)
          (fun _ => hc _))
      obtain ⟨D,hD,T,ρ,θ,ht,hcov,hl⟩ := hn v hv
      choose n x hx hxD hx' using hcov
      let p (i : T) : D := ⟨x i,hxD i⟩
      have ht' := (completePossible_restrict_iff hr T).mpr ht
      obtain ⟨F,G,h⟩ := cut_obstruction (fun i : T => hr i.val) ht' hb hd hX
        (fun x z i => e x z i.val)
        ((mk_le_mk_of_subset hD).trans_lt hsmall)
        (fun ν hh => lt_of_not_ge fun hle => hl ν hle hh) p
      let F' : Section a := fun i => if h : i ∈ T then F ⟨i,h⟩ else (v 0).1 i
      refine ⟨F',G,fun _ c w q hq hF hG hcmp =>
        h (fun i => c i.val) w q hq ?_ hG (fun i => hcmp _ _ (hx i) i.val (hx' i))⟩
      intro i
      simpa only [F',dif_pos i.property] using hF i.val
    exact ⟨(v 0).1,id,fun h => (hv h).elim⟩
  choose F G h using op
  obtain ⟨v,c,w,q,hq,hv,hcmp,hF,hG⟩ := he C hc F G
  exact h v hv c w q hq hF hG hcmp

/-- A single run works for all subfamilies of the visited rows which
still achieve a successful comparison at every coordinate. The subfamily
can be chosen after seeing the run. -/
theorem simultaneous_projection (hr : ∀ i, (a i).IsRegular) (ht : CompletePossible a σ τ)
    (hb : ∀ x, (b x).IsRegular) (hd : δ.IsRegular) (hu : ℵ₁ < δ) (hi : #I < δ)
    (ha : ∀ i, δ < a i) (hX : ∀ x, δ < b x)
    (rank : Section a → Section b) (f : ∀ x, Point (b x) → Section a)
    (C : List (Section a × Section b) → Set X) (hc : ∀ l, #(C l) < δ) :
    ∃ v : ℕ → Section a × Section b, (∀ n x, rank (v n).1 x < (v n).2 x) ∧
      ∀ D ⊆ visited C v, (∀ i, ∃ n, ∃ x ∈ C (pastPairs v n), x ∈ D ∧
        (v n).1 i < f x ((v n).2 x) i) →
      ∃ ν ≥ τ, CompletePossible (fun x : D => b x.val) σ ν := by
  obtain ⟨v,hv,hh⟩ := simultaneous_projection_on hr hb hd hu hi ha hX rank f C hc
  refine ⟨v,hv,fun D hD h => hh D hD univ σ τ ?_ (fun i => h i.val)⟩
  obtain ⟨ht,J,hJ,hc',hc''⟩ := ht
  exact ⟨ht,J,hJ,hc',J.eventually_of_forall (fun i => mem_univ i),hc''⟩

/-- Assume each rank-respecting run eventually covers every coordinate
by a successful comparison in one of the requested rows. Then some run
has a σ-complete possible cofinality at least τ on the rows it visits.
No bound on the full row space X is required. -/
theorem complete_projection (hr : ∀ i, (a i).IsRegular) (ht : CompletePossible a σ τ)
    (hb : ∀ x, (b x).IsRegular) (hd : δ.IsRegular) (hu : ℵ₁ < δ) (hi : #I < δ)
    (ha : ∀ i, δ < a i) (hX : ∀ x, δ < b x)
    (rank : Section a → Section b) (f : ∀ x, Point (b x) → Section a)
    (C : List (Section a × Section b) → Set X) (hc : ∀ l, #(C l) < δ)
    (hcov : ∀ v : ℕ → Section a × Section b, (∀ n x, rank (v n).1 x < (v n).2 x) →
      ∀ i, ∃ n, ∃ x ∈ C (pastPairs v n), (v n).1 i < f x ((v n).2 x) i) :
    ∃ v : ℕ → Section a × Section b, (∀ n x, rank (v n).1 x < (v n).2 x) ∧
      ∃ ν ≥ τ, CompletePossible (fun x : visited C v => b x.val) σ ν := by
  obtain ⟨v,hv,h⟩ := simultaneous_projection hr ht hb hd hu hi ha hX rank f C hc
  refine ⟨v,hv,h _ Subset.rfl ?_⟩
  intro i
  obtain ⟨n,x,hx,hle⟩ := hcov v hv i
  exact ⟨n,x,hx,mem_iUnion.mpr ⟨n,hx⟩,hle⟩

/-- If τ is the maximum of pcf(a) and the rows are themselves drawn from
pcf(a), the bound is exact. The maximum is retained on the selected rows. -/
theorem complete_projection_max (hr : ∀ i, (a i).IsRegular)
    (ht : CompletePossible a σ τ) (hm : ∀ ν, Possible a ν → ν ≤ τ)
    (hp : ∀ x, Possible a (b x)) (hd : δ.IsRegular) (hu : ℵ₁ < δ) (hi : #I < δ)
    (ha : ∀ i, δ < a i)
    (rank : Section a → Section b) (f : ∀ x, Point (b x) → Section a)
    (C : List (Section a × Section b) → Set X) (hκ : ℵ₀ ≤ κ) (hk : κ < δ)
    (hc : ∀ l, #(C l) ≤ κ)
    (hcov : ∀ v : ℕ → Section a × Section b, (∀ n x, rank (v n).1 x < (v n).2 x) →
      ∀ i, ∃ n, ∃ x ∈ C (pastPairs v n), (v n).1 i < f x ((v n).2 x) i) :
    ∃ v : ℕ → Section a × Section b, (∀ n x, rank (v n).1 x < (v n).2 x) ∧
      #(visited C v) ≤ κ ∧ CompletePossible (fun x : visited C v => b x.val) σ τ ∧
      IsGreatest {ν | Possible (fun x : visited C v => b x.val) ν} τ := by
  have hX (x) : δ < b x := by
    obtain ⟨i,hi⟩ := (hp x).lower hr
    exact (ha i).trans_le hi
  obtain ⟨v,hv,ν,hν,hw⟩ := complete_projection hr ht (fun x => (hp x).1) hd hu hi ha hX
    rank f C (fun l => (hc l).trans_lt hk) hcov
  have hsize := visited_size C v hκ hc
  have hu' (ρ) (h : Possible (fun x : visited C v => b x.val) ρ) : ρ ≤ τ :=
    hm ρ (possible_of_possible hr (fun i => hsize.trans_lt (hk.trans (ha i)))
      (fun x => hp x.val) h)
  have hv' := hw.possible (fun x => (hp x.val).1)
  obtain rfl := le_antisymm hν (hu' ν hv')
  exact ⟨v,hv,hsize,hw,hv',fun _ => hu' _⟩

end InfinitaryCombinatorics.PCF
