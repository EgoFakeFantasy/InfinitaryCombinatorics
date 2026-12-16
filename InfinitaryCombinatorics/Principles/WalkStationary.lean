import InfinitaryCombinatorics.Principles.WalkRecovery
import InfinitaryCombinatorics.Principles.Splitting

/-! First thin the upper endpoints cofinally, then press the resulting
finite traces down on a stationary set of targets. The second endpoint can then
be taken arbitrarily high. -/
namespace InfinitaryCombinatorics.WalkRows
open Set Cardinal
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] [NoMaxOrder X]
variable (W : WalkRows X) (hc : ℵ₀ < Order.cof X)
  (small : ∀ d : X, #(Iic d) < Order.cof X)

def endpoints (A : Set X) (d : X) (l : List X) :=
  {z ∈ A | d < z ∧ W.fullLower d z = l}

include hc small in
theorem common_trace {A : Set X} (ha : IsCofinal A) (d : X) :
    ∃ l, IsCofinal (W.endpoints A d l) := by
  let f (l : List (Iic d)) := W.endpoints A d (l.map Subtype.val)
  have cof : IsCofinal (⋃ l, f l) := by
    intro i
    obtain ⟨j,hj⟩ := exists_gt d
    obtain ⟨z,hz,h⟩ := ha (max i j)
    have bd : ∀ t ∈ W.fullLower d z, t ∈ Iic d := by
      intro t ht
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp ht
      exact W.cutSup_le d s
    refine ⟨z,mem_iUnion.mpr ⟨(W.fullLower d z).attachWith (· ∈ Iic d) bd,
      hz,hj.trans_le ((le_max_right _ _).trans h),?_⟩,(le_max_left _ _).trans h⟩
    simp
  obtain ⟨l,hl⟩ := isCofinal_of_isCofinal_iUnion cof
    (by rw [mk_list_eq_max]; exact max_lt hc (small d))
  exact ⟨_,hl⟩

include hc small in
theorem stationary_trace {A S : Set X} (ha : IsCofinal A) (hs : Stationary S)
    (pos : ∀ d ∈ S, ∃ b, b < d) (good : ∀ d ∈ S, ∀ z, d < z → W.Stable d d z) :
    ∃ l, Stationary {d ∈ S | IsCofinal (W.endpoints A d l)} := by
  choose L hL using W.common_trace hc small ha
  choose z hz using fun d => hL d d
  have reg (d) (hd : d ∈ S) : W.lambda d (z d) < d :=
    (W.lambda_lt (pos d hd) _ _).mpr (good d hd _ (hz d).1.2.1)
  obtain ⟨b,hb⟩ := Stationary.press_down hc.ne' small hs reg
  let code (d : X) : List (Iic b) :=
    if h : ∀ t ∈ L d, t ∈ Iic b then (L d).attachWith (· ∈ Iic b) h else []
  obtain ⟨l,hl⟩ := Stationary.stationary_fiber hc.ne' hb code
    (by rw [mk_list_eq_max]; exact max_lt hc (small b))
  refine ⟨l.map Subtype.val,hl.mono ?_⟩
  rintro d ⟨⟨hd,e⟩,rfl⟩
  have bd : ∀ t ∈ L d, t ∈ Iic b := by
    intro t ht
    apply le_of_not_gt
    intro lt
    rw [← (hz d).1.2.2] at ht
    exact (lt_irrefl t) ((W.full_lt.mp (W.stable_of_lambda (e.trans_lt lt))) _ ht)
  have eq : (code d).map Subtype.val = L d := by
    unfold code
    rw [dite_eq_left bd]
    simp
  exact ⟨hd,eq.symm ▸ hL d⟩

variable [Nonempty X]

include hc small in
/-- Every stationary family of targets avoided as accumulation points
of higher rows is hit by the recovery map on every cofinal square. -/
theorem recover_hits {A S : Set X} (ha : IsCofinal A) (hs : Stationary S)
    (pos : ∀ d ∈ S, ∃ b, b < d) (good : ∀ d ∈ S, ∀ z, d < z → W.Stable d d z) :
    ∃ x ∈ A, ∃ z ∈ A, x < z ∧ W.recover x z ∈ S := by
  obtain ⟨l,hl⟩ := W.stationary_trace hc small ha hs pos good
  obtain ⟨a,⟨as',ca⟩,_⟩ := hl _ (PcfProject.isClub_Ici (Classical.arbitrary X))
  obtain ⟨b,hb⟩ := exists_gt a
  have club := PcfProject.strictLimitPoints_isClub hc.ne' ca
  obtain ⟨d,⟨⟨ds,cd⟩,hd⟩,bd⟩ := PcfProject.stationary_isCofinal (hl.inter_club club hc.ne') b
  obtain ⟨y,_,ay,yd⟩ := hd.2 a (hb.trans_le bd)
  obtain ⟨t,ht,yt⟩ := W.cofinal yd
  obtain ⟨x,⟨xa,ax,ex⟩,tx,xd⟩ := hd.2 t (W.below d ht)
  obtain ⟨z,⟨za,dz,ez⟩,_⟩ := cd d
  have ok := good a as' x ax
  have stable : W.Stable x d z := by
    rw [W.full_lt,ez,← ex]
    exact fun _ h => ((W.full_lt.mp ok) _ h).trans ax
  have gap := (ay.trans_le yt).trans_le ((W.cutSup_isLUB x d).1 ⟨ht,tx⟩)
  refine ⟨x,xa,z,za,xd.trans dz,?_⟩
  rwa [W.recover_eq ax.le xd dz.le ok stable (ex.trans ez.symm) gap]

end InfinitaryCombinatorics.WalkRows
