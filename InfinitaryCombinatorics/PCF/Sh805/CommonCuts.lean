import InfinitaryCombinatorics.PCF.Sh805.MissingAnchors

/-!
# One countable support for a prescribed countable family of cuts

The support is selected after the whole family has been given. The
same support works for all tail laws at every one of its target cuts.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section CutBatchSelection

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C D E S H T X : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d a m n : ℕ}
  {i p j : Point δ}

/-- Enumerate all cut / lower-bound requests. At step s only the
first s tests are imposed. Each fixed test fails at finitely many
points of the entire selected set, not just on a filter sum. -/
theorem shared_cut_selection {J : Type u} [Countable J] [Nonempty J]
    (hn : T.Nonempty) (ht : T.Countable) (P : J → Point δ → Prop)
    (h : ∀ i ∈ T, Order.cof (Iio i) = ℵ₀ ∧
      ∃ K, CutLaw E i K ∧ ∀ t, K.Eventually (P t)) :
    ∃ X ⊆ E, X.Countable ∧ T ⊆ StrictLimitPoints X ∧
      ∀ t, {x ∈ X | ¬ P t x}.Finite := by
  classical
  let _ := hn.to_subtype
  let _ : Countable T := ht.to_subtype
  have aux (z : T) : ∃ b : ℕ → Point δ, (∀ m, b m < z.val) ∧
      ∀ j < z.val, ∃ m, j ≤ b m := by
    obtain ⟨hc,K,hK,_⟩ := h z z.property
    obtain ⟨A,hA,ha⟩ := Order.exists_cof_eq (Iio z.val)
    let _ : Countable A := (le_aleph0_iff_set_countable.mp (ha.trans hc).le).to_subtype
    obtain ⟨l,hl⟩ := hK.strict_limit.1
    obtain ⟨w,hw,_⟩ := hA ⟨l,hl⟩
    let _ : Nonempty A := ⟨⟨w,hw⟩⟩
    obtain ⟨b,hb⟩ := exists_surjective_nat A
    refine ⟨fun m => (b m).val.val,fun m => (b m).val.property,fun j hj => ?_⟩
    obtain ⟨v,hv,hle⟩ := hA ⟨j,hj⟩
    obtain ⟨m,hm⟩ := hb ⟨v,hv⟩
    exact ⟨m,by change j ≤ (b m).val.val; rw [hm]; exact hle⟩
  choose b hb hco using aux
  obtain ⟨r,hr⟩ := exists_surjective_nat (T × ℕ)
  obtain ⟨g,hg⟩ := exists_surjective_nat J
  have pick (s : ℕ) (z : T) (m : ℕ) :
      ∃ y ∈ E ∩ Iio z.val, b z m < y ∧ ∀ a < s, P (g a) y := by
    obtain ⟨_,K,hK,hP⟩ := h z z.property
    have he (l : ℕ) : K.Eventually fun y => ∀ a < l, P (g a) y := by
      induction l with
      | zero => exact K.eventually_of_forall fun _ _ h0 => False.elim (Nat.not_lt_zero _ h0)
      | succ l ih =>
        refine K.eventually_mono (K.eventually_and ih (hP (g l))) fun _ hy a ha => ?_
        rcases (Nat.lt_succ_iff.mp ha).eq_or_lt with rfl|hl
        · exact hy.2
        exact hy.1 _ hl
    by_contra hh
    exact hK.ultra.1.not_eventually_of_forall_not
      (fun y hy => hh ⟨y,hy.1,hy.2⟩) (K.eventually_and hK.sites
        (K.eventually_and (hK.finalSeg _ (hb z m)) (he s)))
  choose x hx hy hz using fun s => pick s (r s).1 (r s).2
  refine ⟨range x,?_,countable_range _,?_,?_⟩
  · rintro _ ⟨s,rfl⟩
    exact (hx s).1
  · intro i hi
    let z : T := ⟨i,hi⟩
    refine ⟨⟨_,hb z 0⟩,fun j hj => ?_⟩
    obtain ⟨m,hm⟩ := hco z j hj
    obtain ⟨s,hs⟩ := hr (z,m)
    have hu := hx s
    have hv := hy s
    rw [hs] at hu hv
    exact ⟨x s,mem_range_self _,hm.trans_lt hv,hu.2⟩
  intro t
  obtain ⟨a,rfl⟩ := hg t
  apply ((finite_lt_nat (a+1)).image x).subset
  rintro _ ⟨⟨s,rfl⟩,hbad⟩
  exact ⟨s,Nat.lt_succ_of_le (le_of_not_gt fun hlt => hbad (hz s a hlt)),rfl⟩

theorem CutLaw.eventually_off_finite (h : CutLaw X i U)
    {P : Point δ → Prop} (he : {x ∈ X | ¬ P x}.Finite) :
    U.Eventually P := by
  classical
  have hup : ∀ t, U ≠ Ideal.excludePoint t := by
    rintro t rfl
    have ht := (Ideal.excludePoint_eventually_iff t _).mp h.sites
    exact (lt_irrefl t) ((Ideal.excludePoint_eventually_iff t _).mp (h.finalSeg _ ht.2))
  have hg := h.ultra.eventually_not_mem_finset_of_forall_ne_excludePoint hup he.toFinset
  exact U.eventually_mono (U.eventually_and h.sites hg) fun x hx =>
    Classical.byContradiction fun hno => hx.2 (he.mem_toFinset.mpr ⟨hx.1.1,hno⟩)

end CutBatchSelection

section SharedCutFilter

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C D E S H T X : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d a m n : ℕ}
  {i p j : Point δ}

theorem shared_cut_support (h : CutRowData k μ G C)
    (ht : T ⊆ {i | SharedCutAnchor k μ G E p i a})
    (hn : T.Nonempty) (hs : T.Countable) :
    ∃ X ⊆ E, X.Countable ∧ T ⊆ StrictLimitPoints X ∧
      ∀ i ∈ T, ∀ n ≥ a, {l ∈ X | (l,n+1) ∈ G (horizontalRow k 0 i)}.Finite := by
  let _ := hn.to_subtype
  let _ : Countable T := hs.to_subtype
  let P (w : T × ℕ) (l : Point δ) := (l,a+w.2+1) ∉ G (horizontalRow k 0 w.1.val)
  have aux (j) (hj : j ∈ T) : Order.cof (Iio j) = ℵ₀ ∧
      ∃ K, CutLaw E j K ∧ ∀ t, K.Eventually (P t) := by
    have z : SharedCutAnchor k μ G E p j a := ht hj
    obtain ⟨K,hK,hc⟩ := z.cross h
    exact ⟨z.countable,K,hK,fun w => hc _ (ht w.1.property) _ (Nat.le_add_right a w.2)⟩
  obtain ⟨X,hX,hc,hlim,he⟩ := shared_cut_selection hn hs P aux
  refine ⟨X,hX,hc,hlim,fun i hi n hna => ?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hna
  exact (he (⟨i,hi⟩,m)).subset fun _ hl => ⟨hl.1,fun hno => hno hl.2⟩

end SharedCutFilter

section SharedCutFamily

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C D E S H T X : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d a m n : ℕ}
  {i p j : Point δ}

/-- X is chosen once after the whole countable T is specified.
The cofinality witnesses of its tail laws need not be the same. -/
def SharedCutFamily (k : Point δ → Cardinal.{u}) (E H : Set (Point δ)) (a : ℕ) : Prop :=
  ∀ T ⊆ H, T.Nonempty → T.Countable →
    ∃ X ⊆ E, X.Countable ∧ T ⊆ StrictLimitPoints X ∧
      ∀ i ∈ T, ∀ U, CutLaw X i U → ∃ τ, FullRowsOn k U i a τ

theorem TracePlateau.shared_family (q : TracePlateau k μ G E d)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hC : IsClub C)
    (hf : FiniteRowClub k μ) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hbad : ¬ OmegaOneClub k μ) :
    ∃ a H, PcfProject.Stationary H ∧ H ⊆ StrictLimitPoints E ∧
      (∀ i ∈ H, Order.cof (Iio i) = ℵ₀) ∧ SharedCutFamily k E H a := by
  obtain ⟨p,_,a,ha,hs⟩ := q.shared_anchor h hC hd hf he hbad
  refine ⟨a,_,hs,fun _ hi => SharedCutAnchor.limit hi,
    fun _ hi => SharedCutAnchor.countable hi,?_⟩
  intro T ht hn htc
  obtain ⟨X,hX,hc',hl,hw'⟩ := shared_cut_support h ht hn htc
  refine ⟨X,hX,hc',hl,fun i hi U hu' => ?_⟩
  apply SharedCutAnchor.values (ht hi) h q ha hX hu'
  intro n hna
  exact hu'.eventually_off_finite
    ((hw' i hi n hna).subset fun _ hl' => ⟨hl'.1,not_not.mp hl'.2⟩)

end SharedCutFamily

end InfinitaryCombinatorics.PCF
