import Formalizations.MeetingMAD.GrammarPreserve
import Formalizations.MeetingMAD.GrammarCarrier

namespace Formalizations.MeetingMAD

open Set
open InfinitaryCombinatorics

noncomputable def fitLevels (g : PrefixGrammar) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n+1)).filter (fun k => LevelFit g k n)

theorem fitLevels_mem {g : PrefixGrammar} {n k : ℕ} :
    k ∈ fitLevels g n ↔ k ≤ n ∧ LevelFit g k n := by
  classical
  simp [fitLevels,Nat.lt_succ_iff]

/-- A genuine target box in a late physical target row, with an actual
chosen extension for every complete tuple of its projected pools. -/
structure GrammarMapEntry (g : PrefixGrammar) (height : ℕ → ℕ) (D : Bank BoxTuple)
    (n ell : ℕ) where
  row : ℕ
  late : n ≤ row
  height_le : ell ≤ height row
  pools : BoxTuple
  enc : GrammarEncoding g ell n pools
  point : BoxTuple → Tagged D
  actual : ∀ A ∈ SquareDomain n,
    (point A).val.1 = row ∧ PrefixMatch (enc.encode A) (point A).val.2

theorem grammar_map_entry (g : PrefixGrammar) (height : ℕ → ℕ) (D : Bank BoxTuple)
    (res : GrammarReserve g) (hD : GrammarPositive g height D)
    (n ell : ℕ) (fit : LevelFit g ell n) : Nonempty (GrammarMapEntry g height D n ell) := by
  classical
  obtain ⟨H,hH,hready⟩ := grammar_project_slots g res ell (2*n)
  obtain ⟨row,hrow,h,hh,hle⟩ := hD H n
  obtain ⟨P,hP,hcl⟩ := hle.2
  have hell : ell ≤ h := hH.trans (le_of_lt hh)
  let Q := projectedPools (g.r ell) (g.r h) P
  obtain ⟨E⟩ := exists_grammar_encoding g ell n Q fit (hready h (le_of_lt hh) P hP)
  have hext (A : BoxTuple) (hA : A ∈ SquareDomain n) :
      ∃ p : Tagged D, p.val.1 = row ∧ PrefixMatch (E.encode A) p.val.2 := by
    have hm := E.member hA
    obtain ⟨u,hu,hm'⟩ := (prefixBox_projection (g.rmono ell h hell)
      (PartsSizes.fits_widths (g.sameLength h) hP) hm.1).1 hm.2
    obtain ⟨leaf,hl,hml⟩ := hcl u hu
    exact ⟨⟨(row,leaf),hl⟩,rfl,hm'.trans hml⟩
  have hn : (SquareDomain n).Nonempty := by
    refine ⟨List.replicate n (Finset.range n),?_⟩
    simp [SquareDomain,Finset.range_subset_range] <;> omega
  obtain ⟨A₀,hA₀⟩ := hn
  obtain ⟨p₀,_,_⟩ := hext A₀ hA₀
  let f : BoxTuple → Tagged D := fun A => if ht : A ∈ SquareDomain n then Classical.choose (hext A ht) else p₀
  refine ⟨⟨row,hrow,hell.trans hle.1,Q,E,f,fun A hA => ?_⟩⟩
  simp only [f,dite_eq_left hA]
  exact Classical.choose_spec (hext A hA)

/-- One target map entry per physical square row. The level is chosen
maximally subject only to the actual finite coordinate arities fitting
in that row; any fixed lower signature eventually fits. -/
noncomputable def grammarEntryAt (g : PrefixGrammar) (height : ℕ → ℕ) (D : Bank BoxTuple)
    (res : GrammarReserve g) (hD : GrammarPositive g height D) (n : ℕ)
    (hne : (fitLevels g n).Nonempty) :
    GrammarMapEntry g height D n ((fitLevels g n).max' hne) :=
  Classical.choice (grammar_map_entry g height D res hD n _
    ((fitLevels_mem.mp (Finset.max'_mem _ hne)).2))

noncomputable def grammarDefault (g : PrefixGrammar) (height : ℕ → ℕ) (D : Bank BoxTuple)
    (hD : GrammarPositive g height D) : Tagged D := by
  have h : Nonempty (Tagged D) := by
    obtain ⟨n,_,k,_,_,pools,hP,hcl⟩ := hD 0 0
    obtain ⟨t,ht⟩ := (PartsSizes.fits_widths (g.sameLength k) hP).exists_tuple
    obtain ⟨leaf,hl,_⟩ := hcl t ht
    exact ⟨⟨(n,leaf),hl⟩⟩
  exact Classical.choice h

noncomputable def squareToGrammar (g : PrefixGrammar) (height : ℕ → ℕ) (D : Bank BoxTuple)
    (res : GrammarReserve g) (hD : GrammarPositive g height D) (p : SquarePoint) : Tagged D := by
  classical
  exact if hne : (fitLevels g p.val.1).Nonempty then
    (grammarEntryAt g height D res hD p.val.1 hne).point p.val.2
  else grammarDefault g height D hD

theorem squareToGrammar_at {g : PrefixGrammar} {height : ℕ → ℕ} {D : Bank BoxTuple}
    {res : GrammarReserve g} {hD : GrammarPositive g height D} (p : SquarePoint)
    (hne : (fitLevels g p.val.1).Nonempty) :
    squareToGrammar g height D res hD p =
      (grammarEntryAt g height D res hD p.val.1 hne).point p.val.2 := by
  classical
  simp [squareToGrammar,hne]

/-- Fixed finite width demand is eventually below the source's witness
level. This is the only rate selection used in the reduction. -/
theorem grammar_level_bound (g : PrefixGrammar) (k : ℕ) : ∃ B ≥ k,
    (g.r k).length ≤ B ∧ ∀ i < (g.r k).length, natAt (g.r k) i + natAt (g.e k) i ≤ B := by
  let w : ℕ → ℕ := fun i => natAt (g.r k) i + natAt (g.e k) i
  let B := max k (max (g.r k).length ((Finset.range (g.r k).length).sup w))
  refine ⟨B,le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),fun i hi => ?_⟩
  exact (Finset.le_sup (f := w) (Finset.mem_range.mpr hi)).trans
    ((le_max_right _ _).trans (le_max_right _ _))

/-- The numerical deterministic complete-prefix grammar has a true
Katětov maximum: the actual tagged diagonal square. No arbitrary map
between abstract rank bounds is used. -/
theorem squareToGrammar_reduces (g : PrefixGrammar) (height : ℕ → ℕ) (D : Bank BoxTuple)
    (res : GrammarReserve g) (hD : GrammarPositive g height D)
    (U : Set (Tagged D)) (hU : (grammarIdeal g height D res).Small (· ∈ U)) :
    squareIdeal.Small (· ∈ squareToGrammar g height D res hD ⁻¹' U) := by
  classical
  let f := squareToGrammar g height D res hD
  change squareIdeal.Small (· ∈ f ⁻¹' U)
  by_contra hbad
  change GrammarSmall g height (trace D U) at hU
  obtain ⟨K,N,hKN⟩ := hU
  let k := K+1
  obtain ⟨B,hBk,hBd,hBw⟩ := grammar_level_bound g k
  let R := trace SquareDomain (f ⁻¹' U)
  have hpos : SquarePositive R := (squarePositive_iff_not_small _).2 hbad
  obtain ⟨n,hn,t,ht,hl⟩ := hpos B (max B N)
  have hBn : B ≤ n := (le_max_left _ _).trans hn
  have hfit : LevelFit g k n := ⟨hBd.trans hBn,fun i hi => by have := hBw i hi; omega⟩
  have hmem : k ∈ fitLevels g n := fitLevels_mem.mpr ⟨hBk.trans hBn,hfit⟩
  have hne : (fitLevels g n).Nonempty := ⟨k,hmem⟩
  let ell := (fitLevels g n).max' hne
  let E := grammarEntryAt g height D res hD n hne
  have hkel : k ≤ ell := Finset.le_max' _ _ hmem
  have hpr := E.enc.preserves hkel (by omega : 0 < t)
    ⟨hBd.trans ht.le,fun i hi => (hBw i hi).trans ht.le⟩ hl
  obtain ⟨P,hP,hcl⟩ := hpr
  apply hKN E.row ((le_max_right _ _).trans (hn.trans E.late)) k (by dsimp [k]; omega)
  refine ⟨hkel.trans E.height_le,P,hP,fun u hu => ?_⟩
  obtain ⟨v,hv,hmu⟩ := hcl u hu
  obtain ⟨a,ha,rfl⟩ := hv
  obtain ⟨hd,hh⟩ := ha
  let p : SquarePoint := ⟨(n,a),hd⟩
  have hf : f p = E.point a := squareToGrammar_at p hne
  have hfa : f p ∈ U := hh
  obtain ⟨hr,hm⟩ := E.actual a hd
  have heq : (f p).val.1 = E.row := hf ▸ hr
  have hlegal : (f p).val.2 ∈ D E.row := by simpa only [heq] using (f p).property
  refine ⟨(f p).val.2,⟨hlegal,?_⟩,?_⟩
  · have htag : (⟨(E.row,(f p).val.2),hlegal⟩ : Tagged D) = f p := Subtype.ext (Prod.ext heq.symm rfl)
    rw [htag]
    exact hfa
  · rw [hf]
    exact hmu.trans hm

/-- The actual map above witnesses the Katětov maximum. -/
theorem grammarIdeal_katetov_square (g : PrefixGrammar) (height : ℕ → ℕ) (D : Bank BoxTuple)
    (res : GrammarReserve g) (hD : GrammarPositive g height D) :
    SetIdeal.Katetov (grammarIdeal g height D res) squareIdeal :=
  ⟨squareToGrammar g height D res hD,squareToGrammar_reduces g height D res hD⟩

end Formalizations.MeetingMAD