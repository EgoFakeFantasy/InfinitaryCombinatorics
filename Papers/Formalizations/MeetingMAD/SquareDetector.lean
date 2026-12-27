import Formalizations.MeetingMAD.FiniteDetector

namespace Formalizations.MeetingMAD

open Set

def squarePull (Q : Set SquarePoint) (f : SquarePoint → ℕ) (W : Set ℕ) : Set SquarePoint :=
  Q ∩ f ⁻¹' W

noncomputable def squareProject (d : ℕ) (Q : Set SquarePoint) : Bank BoxTuple :=
  fun n => prefixImage n d (trace SquareDomain Q n)

theorem squarePull_mono {Q : Set SquarePoint} {f : SquarePoint → ℕ} {A B : Set ℕ}
    (h : A ⊆ B) : squarePull Q f A ⊆ squarePull Q f B := fun _ hx => ⟨hx.1,h hx.2⟩

theorem squareProject_mono {d : ℕ} {A B : Set SquarePoint} (h : A ⊆ B) :
    ∀ n, squareProject d A n ⊆ squareProject d B n :=
  fun n => Set.image_mono (Set.inter_subset_inter_left _ (trace_mono h n))

theorem squareProject_union (d : ℕ) (A B : Set SquarePoint) :
    squareProject d (A ∪ B) = fun n => squareProject d A n ∪ squareProject d B n := by
  funext n
  unfold squareProject
  rw [trace_union]
  exact prefixImage_union _ _ _ _

theorem squarePull_finite_small {Q : Set SquarePoint} {f : SquarePoint → ℕ}
    (h : ∀ x : ℕ, squareIdeal.Small (fun p => p ∈ squarePull Q f {x}))
    {W : Set ℕ} (hW : W.Finite) :
    squareIdeal.Small (fun p => p ∈ squarePull Q f W) := by
  classical
  induction W, hW using Set.Finite.induction_on with
  | empty =>
    apply squareIdeal.subset_small squareIdeal.empty_small
    intro p hp
    exact hp.2
  | @insert x W hW hnot ih =>
    apply squareIdeal.subset_small (squareIdeal.union_small (h x) ih)
    intro p hp
    rcases Set.mem_insert_iff.mp hp.2 with hx | hx
    · exact Or.inl ⟨hp.1,hx⟩
    · exact Or.inr ⟨hp.1,hx⟩

theorem squareTail_positive {Q : Set SquarePoint} {f : SquarePoint → ℕ}
    (hQ : ¬squareIdeal.Small (fun p => p ∈ Q))
    (h : ∀ x : ℕ, squareIdeal.Small (fun p => p ∈ squarePull Q f {x})) (M : ℕ) :
    ¬squareIdeal.Small (fun p => p ∈ squarePull Q f {x | M < x}) := by
  intro hbad
  have hs := squarePull_finite_small h (Finset.range (M+1)).finite_toSet
  apply hQ
  apply squareIdeal.subset_small (squareIdeal.union_small hs hbad)
  intro p hp
  by_cases hgt : M < f p
  · exact Or.inr ⟨hp,hgt⟩
  · exact Or.inl ⟨hp,Finset.mem_range.mpr (by omega)⟩

/-- A single genuine artificial packet, whose edges are sent to actual
physical square leaves of the held source, with separated target values
from earlier packets. -/
structure SquareDetectorEntry (f : SquarePoint → ℕ) (Q : Set SquarePoint) (d : ℕ) where
  row : ℕ
  size : ℕ
  after : ℕ
  pools : BoxTuple
  maps : List (ℕ ↪ ℕ)
  coord : CoordMaps (List.replicate d d) maps (Finset.range size) pools
  point : Finset ℕ → SquarePoint
  actual : ∀ e ∈ edgeDomain (List.replicate d d).sum (Finset.range size),
    point e ∈ Q ∧ after < f (point e) ∧ (point e).val.1 = row ∧
      truncTuple d d (point e).val.2 = groupedMap (List.replicate d d) maps e

noncomputable def SquareDetectorEntry.bound {f Q d} (E : SquareDetectorEntry f Q d) : ℕ :=
  ((Finset.range E.size).powersetCard (List.replicate d d).sum).sup (fun e => f (E.point e))

theorem SquareDetectorEntry.le_bound {f Q d} (E : SquareDetectorEntry f Q d)
    {e : Finset ℕ} (he : e ∈ edgeDomain (List.replicate d d).sum (Finset.range E.size)) :
    f (E.point e) ≤ E.bound :=
  Finset.le_sup (f := fun e => f (E.point e)) (Finset.mem_powersetCard.mpr ⟨he.1,he.2⟩)

theorem exists_square_detector_entry (Q : Set SquarePoint) (f : SquarePoint → ℕ)
    (hQ : ¬squareIdeal.Small (fun p => p ∈ Q))
    (h : ∀ x : ℕ, squareIdeal.Small (fun p => p ∈ squarePull Q f {x}))
    (d N K M : ℕ) :
    ∃ E : SquareDetectorEntry f Q d, N ≤ E.row ∧ K < E.size ∧ E.after = M := by
  classical
  let Q' := squarePull Q f {x | M < x}
  have hQ' : SquarePositive (trace SquareDomain Q') :=
    (squarePositive_iff_not_small _).2 (squareTail_positive hQ h M)
  have hproj := squarePositive_projection _ hQ' d
  obtain ⟨n,hn,k,hk,pools,hp,hbox⟩ := hproj K N
  obtain ⟨fs,hfs⟩ := exists_coordMaps (List.replicate d d) pools k k le_rfl hp
  let ks := List.replicate d d
  have hpoint (e : Finset ℕ) (he : e ∈ edgeDomain ks.sum (Finset.range k)) :
      ∃ p : SquarePoint, p ∈ Q ∧ M < f p ∧ p.val.1 = n ∧
        truncTuple d d p.val.2 = groupedMap ks fs e := by
    obtain ⟨leaf,hleaf,hleq⟩ := hbox _ (groupedMap_member hfs he)
    obtain ⟨hlegal,hmem⟩ := hleaf.1
    let p : SquarePoint := ⟨(n,leaf),hlegal⟩
    exact ⟨p,hmem.1,hmem.2,rfl,hleq⟩
  let dummy : SquarePoint := ⟨(0,[]),by simp [SquareDomain]⟩
  let point : Finset ℕ → SquarePoint := fun e =>
    if h : e ∈ edgeDomain ks.sum (Finset.range k) then Classical.choose (hpoint e h) else dummy
  have hactual (e : Finset ℕ) (he : e ∈ edgeDomain ks.sum (Finset.range k)) :
      point e ∈ Q ∧ M < f (point e) ∧ (point e).val.1 = n ∧
        truncTuple d d (point e).val.2 = groupedMap ks fs e := by
    simp only [point,dite_eq_left he]
    exact Classical.choose_spec (hpoint e he)
  exact ⟨⟨n,k,M,pools,fs,hfs,point,hactual⟩,hn,hk,rfl⟩

/-- For each fixed square depth, the finite-arity detector is applied to
an actual artificial clique bank of total arity d*d. Its positive output
gives a genuine full prefix box of growing width in the original source. -/
theorem square_fixed_depth_detector {F Spl : Set (Set ℕ)} (h : DetectorTables F Spl)
    (Q : Set SquarePoint) (f : SquarePoint → ℕ)
    (hQ : ¬squareIdeal.Small (fun p => p ∈ Q))
    (hsmall : ∀ x : ℕ, squareIdeal.Small (fun p => p ∈ squarePull Q f {x}))
    (d : ℕ) :
    ∃ W ∈ F, BoxPositive (List.replicate d d) (squareProject d (squarePull Q f W)) := by
  classical
  let pick (N K M : ℕ) := Classical.choose (exists_square_detector_entry Q f hQ hsmall d N K M)
  have hpick (N K M : ℕ) : N ≤ (pick N K M).row ∧ K < (pick N K M).size ∧
      (pick N K M).after = M := Classical.choose_spec (exists_square_detector_entry Q f hQ hsmall d N K M)
  let E : ℕ → SquareDetectorEntry f Q d :=
    Nat.rec (pick 0 0 0) (fun j e => pick (e.row+1) (j+1) (max e.after e.bound))
  have hrow : StrictMono (fun j => (E j).row) :=
    strictMono_nat_of_lt_succ (fun j => lt_of_lt_of_le (Nat.lt_succ_self _) (hpick _ _ _).1)
  have hsize (j : ℕ) : j < (E j).size := by cases j <;> exact (hpick _ _ _).2.1
  have hafter (j : ℕ) : (E (j+1)).after = max (E j).after (E j).bound := (hpick _ _ _).2.2
  have hamono : Monotone (fun j => (E j).after) :=
    monotone_nat_of_le_succ (fun j => by rw [hafter]; exact le_max_left _ _)
  have hbound_later {i j : ℕ} (hij : i < j) : (E i).bound ≤ (E j).after := by
    apply le_trans _ (hamono (Nat.succ_le_of_lt hij))
    change (E i).bound ≤ (E (i+1)).after
    rw [hafter]
    exact le_max_right _ _
  let ks := List.replicate d d
  let V : VertexBank := fun j => Finset.range (E j).size
  let f' : ℕ → Finset ℕ → ℕ := fun j e => f ((E j).point e)
  have hgV : Growing V := by
    intro K N
    let j := max K N
    refine ⟨j,le_max_right _ _,?_⟩
    change K < (Finset.range (E j).size).card
    rw [Finset.card_range]
    exact lt_of_le_of_lt (le_max_left _ _) (hsize j)
  have hsep : TargetSeparated ks.sum V f' := by
    intro i j hij _ _ e he e' he'
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact (lt_of_le_of_lt (le_trans ((E i).le_bound he) (hbound_later hlt))
        ((E j).actual e' he').2.1).ne
    · exact (lt_of_le_of_lt (le_trans ((E j).le_bound he') (hbound_later hlt))
        ((E i).actual e he).2.1).ne.symm
  obtain ⟨W,hW,hpos⟩ := finite_full_detector h ks.sum V hgV f' hsep
  refine ⟨W,hW,fun K N => ?_⟩
  obtain ⟨j,hj,hbig⟩ := hpos (ks.length*(K+1)) N
  change ks.length*(K+1) < cliqueRank ks.sum (V j) (pullGraph f' W j) at hbig
  obtain ⟨X,hXV,hcl,hXcard⟩ := exists_cliqueRank_witness
    (show 0 < cliqueRank ks.sum (V j) (pullGraph f' W j) by omega)
  obtain ⟨pools,hp,hbox⟩ := groupedMap_box ks (E j).maps X (E j).coord.length_eq
    (K+1) (by omega)
  refine ⟨(E j).row,hj.trans (hrow.id_le j),K+1,by omega,pools,hp,?_⟩
  intro t ht
  obtain ⟨e,he,hte⟩ := hbox t ht
  have hvalid := edgeDomain_mono hXV he
  obtain ⟨hpQ,hpM,hrowEq,hprefix⟩ := (E j).actual e hvalid
  have hpW := hcl e he.1 he.2
  let p := (E j).point e
  have htrace : p.val.2 ∈ trace SquareDomain (squarePull Q f W) (E j).row := by
    have hrow : p.val.1 = (E j).row := hrowEq
    have hlegal : p.val.2 ∈ SquareDomain (E j).row := by simpa [← hrow] using p.property
    refine ⟨hlegal,?_⟩
    have heq : (⟨((E j).row,p.val.2),hlegal⟩ : SquarePoint) = p :=
      Subtype.ext (Prod.ext hrow.symm rfl)
    rw [heq]
    exact ⟨hpQ,hpW⟩
  exact ⟨p.val.2,⟨htrace,by simpa [← hrowEq] using p.property⟩,hprefix.trans hte⟩

/-- A positive fixed-depth prefix projection produces actual square-level
witnesses in arbitrarily late physical rows. -/
theorem projected_positive_level {d : ℕ} {Q : Set SquarePoint}
    (h : BoxPositive (List.replicate d d) (squareProject d Q)) (N : ℕ) :
    ∃ n ≥ N, HasSquare n d (trace SquareDomain Q n) := by
  obtain ⟨n,hn,k,hk,hbox⟩ := h (2*d) (max N d)
  exact ⟨n,by omega,by omega,hbox.shrink (by omega)⟩

/-- The final diagonal-square detector, using the actual countable table
of finite-depth opposite witnesses. It works at any height at which that
table system exists, including the low-height s<b regime. -/
theorem square_full_detector {F Spl : Set (Set ℕ)} (h : DetectorTables F Spl)
    (Q : Set SquarePoint) (f : SquarePoint → ℕ)
    (hQ : ¬squareIdeal.Small (fun p => p ∈ Q))
    (hsmall : ∀ x : ℕ, squareIdeal.Small (fun p => p ∈ squarePull Q f {x})) :
    ∃ W ∈ F, ¬squareIdeal.Small (fun p => p ∈ squarePull Q f W) := by
  classical
  by_contra! hbad
  choose W hW hproj using (fun j => square_fixed_depth_detector h Q f hQ hsmall (j+1))
  obtain ⟨u,hu,hcover,hout⟩ := h.table W hW
  have hpos (j : ℕ) : ∃ i, u i = W j := hcover (Set.mem_range_self j)
  choose pos hposEq using hpos
  have exists_cell (j : ℕ) : ∃ i, BoxPositive (List.replicate (j+1) (j+1))
      (squareProject (j+1) (squarePull Q f (firstCell u i))) := by
    let d := j+1
    let B : ℕ → Bank BoxTuple := fun i => squareProject d (squarePull Q f (firstCell u i))
    by_contra! hnone
    have hsmallB : ∀ i, BoxSmall (List.replicate d d) (B i) := by
      intro i
      by_contra hnot
      exact hnone i ((boxPositive_iff_not_small _ _).2 hnot)
    have hprefix : ∀ m, BoxSmall (List.replicate d d) (prefixUnion B m) := by
      intro m
      induction m with
      | zero => exact hsmallB 0
      | succ m ih => exact boxSmall_union _ _ _ ih (hsmallB (m+1))
    have hsub : ∀ n, squareProject d (squarePull Q f (W j)) n ⊆ prefixUnion B (pos j) n := by
      intro n t ht
      obtain ⟨leaf,hleaf,hEq⟩ := ht
      obtain ⟨hd,hp⟩ := hleaf.1
      have hw : f (⟨(n,leaf),hd⟩ : SquarePoint) ∈ u (pos j) := by rw [hposEq]; exact hp.2
      have hi := firstIndex_spec hw
      exact subset_prefixUnion B hi.1 n
        ⟨leaf,⟨⟨hd,hp.1,hi.2⟩,hleaf.2⟩,hEq⟩
    obtain ⟨K,N,hN⟩ := hprefix (pos j)
    obtain ⟨n,hn,k,hk,hbox⟩ := hproj j K N
    exact hN n hn k hk (hbox.mono (hsub n))
  choose col hcol using exists_cell
  have hfiber (i : ℕ) : {j | col j = i}.Finite := by
    have hWsmall : squareIdeal.Small (fun p => p ∈ squarePull Q f (firstCell u i)) :=
      squareIdeal.subset_small (hbad (u i) (hu i))
        (fun p hp => squarePull_mono (firstCell_subset u i) hp)
    obtain ⟨K,hK⟩ := hWsmall
    apply (finite_Iic K).subset
    intro j hj
    change j ≤ K
    by_contra! hgt
    have hprojSmall := squareSmall_projection hK (d := j+1) (by omega)
    have hp := hcol j
    rw [hj] at hp
    exact (boxPositive_iff_not_small _ _).1 hp hprojSmall
  have hRange : (Set.range col).Infinite := by
    intro hf
    apply (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)
    exact (hf.biUnion (fun i _ => hfiber i)).subset (fun j _ => Set.mem_iUnion₂.mpr
      ⟨col j,Set.mem_range_self j,rfl⟩)
  obtain ⟨S,hS,hSplit⟩ := h.splitting (Set.range col) hRange
  have hI₁ : {j | col j ∈ S}.Infinite := by
    intro hf
    exact hSplit.1 ((hf.image col).subset (by rintro x ⟨⟨j,rfl⟩,hx⟩; exact ⟨j,hx,rfl⟩))
  have hI₂ : {j | col j ∉ S}.Infinite := by
    intro hf
    exact hSplit.2 ((hf.image col).subset (by rintro x ⟨⟨j,rfl⟩,hx⟩; exact ⟨j,hx,rfl⟩))
  obtain ⟨U,hU,hside⟩ := hout S hS
  have hposU : SquarePositive (trace SquareDomain (squarePull Q f U)) := by
    intro K N
    rcases hside with hside | hside
    · obtain ⟨j,hj,hjK⟩ := exists_nat_gt_of_infinite hI₁ K
      obtain ⟨n,hn,hlev⟩ := projected_positive_level (hcol j) N
      exact ⟨n,hn,j+1,by omega,hlev.mono
        (trace_mono (squarePull_mono ((firstCell_in_union (show col j ∈ S from hj)).trans hside)) n)⟩
    · obtain ⟨j,hj,hjK⟩ := exists_nat_gt_of_infinite hI₂ K
      obtain ⟨n,hn,hlev⟩ := projected_positive_level (hcol j) N
      exact ⟨n,hn,j+1,by omega,hlev.mono
        (trace_mono (squarePull_mono ((firstCell_out_union (show col j ∉ S from hj)).trans hside)) n)⟩
  exact (squarePositive_iff_not_small _).1 hposU (hbad U hU)

end Formalizations.MeetingMAD