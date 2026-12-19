import InfinitaryCombinatorics.PCF.Sh805.RowAnchors

/-!
# Simultaneous late-row jumps in Gitik–Schindler–Shelah, Theorem 2.7

A necessary condition for failure, and a sufficient short-row criterion.
There is a single law per cut for all late rows and the terminal slot;
no claim is made here that this obstruction is impossible.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section TailJumpForcing

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

theorem RowAnchor.jump (h : RowAnchor μ B j U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hm : μ.IsSingular) (hb : omegaStep (k i) < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k) (hs : (k i).IsSingular)
    (hB : JechSystem (rowArray k) B) (hC : TracePlateau k μ B C d)
    (hu : CutLaw C i U)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν))
    (hn : (j,n+1) ∉ B (horizontalRow k 0 i))
    (hi : ∀ m ≥ n, (i,m+1) ∈ B (horizontalRow k 0 i)) :
    finStep (omegaStep (k i)) (n+1) ≤ ν := by
  by_contra! hlo
  have hν := hlo.trans (finStep_lt hb hm _)
  have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hu.strict_limit)
  have hf := hu.lower hc hg hlim hs (fun j => finStep_regular (hk j) n)
    (fun _ => lt_finStep_succ _ n) ht
  have hval := hC.rows n ν hν ⟨U,hu.ultra,fun he =>
    (hu.ultra.small_iff_not_eventually _).mp he
      (U.eventually_mono hu.sites fun _ h' => h'.1),ht⟩
  obtain ⟨m,hm',he⟩ := finite_level_of_row hs hf hlo hval
  have hj := h.at_value hk hp hB hu.ultra ht hν
  rw [he] at hj
  exact hn (hB.transitive _ (i,m+1) (hi m hm') hj)

def FullRowsOn (k : Point δ → Cardinal.{u}) (U : Ideal (Point δ))
    (i : Point δ) (a : ℕ) (τ : Cardinal.{u}) : Prop :=
  HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) ∧
    omegaStep (omegaStep (k i)) < τ ∧
    ∀ n ≥ a, ∃ ν ≤ τ, HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν) ∧
      finStep (omegaStep (k i)) (n+1) ≤ ν

end TailJumpForcing

section PureAnchorEscape

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

theorem RowAnchor.all_late (h : RowAnchor μ B j U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hm : μ.IsSingular) (hb : omegaStep (k i) < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k) (hs : (k i).IsSingular)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hC : TracePlateau k μ B C d)
    (hu : CutLaw C i U) (hj : (j,0) ∉ B (horizontalRow k 0 i)) :
    ∃ a ≥ d, ∃ τ, FullRowsOn k U i a τ := by
  obtain ⟨l,hl⟩ := missing_pure_tail hk hw hB hj
  obtain ⟨r,hr⟩ := omegaStep_tail (hk i) (rowArray_regular hk)
    (rowArray_progressive hk hp) (hw i) (r := fun n => (i,n+1)) (fun _ => rfl)
      (hB.generates _)
  let a := max d (max l r)
  obtain ⟨τ,hτ,ht⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun x => rowArray_regular hk (x,0)) hu.ultra
  have hall (n : ℕ) (hn : a ≤ n) : ∃ ν ≤ τ,
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν) ∧
        finStep (omegaStep (k i)) (n+1) ≤ ν := by
    obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
      (fun t => finStep_regular (hk t) n) hu.ultra
    have hw' := (le_max_right d (max l r)).trans hn
    exact ⟨ν,hC.pure_le_terminal hk hp hB hu ht ((le_max_left _ _).trans hn) hv,hv,
      h.jump hk hp hm hb hg hc hs hB hC hu hv (hl n ((le_max_left _ _).trans hw'))
        (fun m hmn => hr _ (((le_max_right _ _).trans hw').trans hmn))⟩
  refine ⟨a,le_max_left _ _,τ,ht,?_,hall⟩
  refine lt_of_le_of_ne ?_ (fun he =>
    (omegaStep_singular ((hk i).trans (lt_omegaStep _).le)).not_isRegular (he.symm ▸ hτ))
  by_contra! hlt
  obtain ⟨n,hn⟩ := below_omegaStep hlt
  obtain ⟨ν,hv,_,hν⟩ := hall (max a n) (le_max_left _ _)
  exact hn.not_ge ((((finStep_strictMono _).monotone
    (Nat.succ_le_succ (le_max_right a n))).trans hν).trans hv)

theorem missing_anchor_of_jump (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hu : CutLaw C i U)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hlo : horizontalRow k 0 i < τ) :
    ∃ j ∈ C, j < i ∧ (j,0) ∉ B (horizontalRow k 0 i) := by
  by_contra hn
  apply hlo.not_ge
  apply terminal_le_of_mem hk hp hB hu.ultra ht
  exact U.eventually_mono hu.sites fun l hl => Classical.byContradiction
    (fun hm => hn ⟨l,hl.1,hl.2,hm⟩)

end PureAnchorEscape

section StationaryFullRows

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

theorem TracePlateau.stationary_full_rows (hC : TracePlateau k μ B C d)
    (hf : FiniteRowClub k μ) (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hbad : ¬ OmegaOneClub k μ) :
    ∃ j ∈ C, ∃ a ≥ d, PcfProject.Stationary
      {i ∈ StrictLimitPoints C | j < i ∧ (j,0) ∉ B (horizontalRow k 0 i) ∧
        ∃ U, CutLaw C i U ∧ RowAnchor μ B j U ∧ ∃ τ, FullRowsOn k U i a τ} := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  obtain ⟨F,hF,hanchor⟩ := row_anchor_club hd hu hk hB hC.stationary hC.rows
  have hs := hf.stationary_terminal_jumps hm hd hu hk hb hg hc he hw
    (stationary_inter_isClub hcf hC.stationary hF) hbad
  let Z := {i ∈ StrictLimitPoints (C ∩ F) | ∃ V, CutLaw (C ∩ F) i V ∧
    ∃ τ, omegaStep (omegaStep (k i)) < τ ∧
      HasTrueCofinality (frame (horizontalRow k 0) V) (length τ)}
  have aux (i) (hi : i ∈ Z) : ∃ j < i, j ∈ C ∧ (j,0) ∉ B (horizontalRow k 0 i) ∧
      ∃ a ≥ d, ∃ U, CutLaw C i U ∧ RowAnchor μ B j U ∧ ∃ τ, FullRowsOn k U i a τ := by
    have hi' := strictLimitPoints_subset_of_dirSupClosed hF.dirSupClosed
      (strictLimitPoints_mono inter_subset_right hi.1)
    have hl := isSuccLimit_of_mem_strictLimitPoints_univ
      (strictLimitPoints_mono (subset_univ _) hi.1)
    obtain ⟨V,hV,τ,hlt,ht⟩ := hi.2
    have hh : horizontalRow k 0 i < τ := (finStep_lt_omegaStep (omegaStep (k i)) 1).trans hlt
    obtain ⟨j,hj,hji,hn⟩ := missing_anchor_of_jump h0 hp hB hV ht hh
    obtain ⟨W,hW,hj'⟩ := hanchor i hi' j hj hji
    obtain ⟨t,hit⟩ := exists_gt i
    obtain ⟨l,hc',htl⟩ := stationary_isCofinal hC.stationary t
    have hμ := (omegaStep_le (hg (hit.trans_le htl)) (hC.singular l hc')).trans_lt (hb l)
    obtain ⟨a,ha,hτ⟩ := hj'.all_late h0 hp hm hμ hg hc (hc.singular hg hl hu (hk i))
      hw hB hC hW hn
    exact ⟨j,hji,hj.1,hn,a,ha,W,hW,hj',hτ⟩
  choose! f hf' hfj hfn hfa using aux
  obtain ⟨j,Y,hY,hy,hyj⟩ := exists_stationary_subset_eqOn_const_of_small_initial_segments
    hcf (smallInitialSegments_ord_toType_of_isRegular hd) hs (f := f) hf'
  choose! g hg' hv using hfa
  obtain ⟨a,L,hL,hl,hla⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω g hy
  obtain ⟨i,hi⟩ := stationary_nonempty hl
  have hi' := hY (hL hi)
  refine ⟨j,(show f i = j from hyj (hL hi)) ▸ hfj i hi',a,
    (hg' i hi').trans_eq (hla hi),stationary_mono ?_ hl⟩
  intro t ht
  have ht' : t ∈ Z := hY (hL ht)
  rw [← show f t = j from hyj (hL ht),← show g t = a from hla ht]
  exact ⟨strictLimitPoints_mono inter_subset_left ht'.1,hf' t ht',hfn t ht',hv t ht'⟩

end StationaryFullRows

section FullRowTransfer

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

theorem FiniteRowClub.stationary_full_rows (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hC : PcfProject.Stationary C) :
    ∃ a, PcfProject.Stationary {i ∈ StrictLimitPoints C |
      ∃ U, CutLaw C i U ∧ ∃ τ, FullRowsOn k U i a τ} := by
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  obtain ⟨F,hF⟩ := jech_9_5 (rowArray_regular h0) (rowArray_progressive h0 hp)
  obtain ⟨Y,hY,r,hy⟩ := hf.trace_plateau hd hu hk hg hc hw hF hC
  obtain ⟨_,_,a,_,hs⟩ := hy.stationary_full_rows hf hm hd hu hk hb hg hc he hw hF hbad
  refine ⟨a,stationary_mono ?_ hs⟩
  rintro i ⟨hi,_,_,W,hW,_,hτ⟩
  exact ⟨strictLimitPoints_mono hY hi,W,hW.enlarge hY,hτ⟩

theorem FiniteRowClub.omega_of_recurrent_short_rows (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hC : PcfProject.Stationary C) (hD : IsClub D)
    (hshort : ∀ i ∈ D, i ∈ StrictLimitPoints C → ∀ U, CutLaw C i U →
      ∀ a : ℕ, ∃ n ≥ a, ∃ ν,
        HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν) ∧
          ν < finStep (omegaStep (k i)) (n+1)) : OmegaOneClub k μ := by
  by_contra hn
  obtain ⟨a,hs⟩ := hf.stationary_full_rows hm hd hu hk hb hg hc he hw hn hC
  obtain ⟨i,⟨hi,W,hw',_,hv⟩,hi'⟩ := stationary_meets_club hs hD
  obtain ⟨n,hn',ν,hν,hlt⟩ := hshort i hi' hi W hw' a
  obtain ⟨ρ,_,hρ,hle⟩ := hv.2.2 n hn'
  exact hlt.not_ge (hle.trans_eq (unique_tcf _ hρ hν))

end FullRowTransfer

end InfinitaryCombinatorics.PCF
