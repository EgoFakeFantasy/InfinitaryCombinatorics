import InfinitaryCombinatorics.MAD.ClosedWitness

/-! A cardinality-preserving closed lift of a Borel maximal eventually
different family. We adapt the prefix coding used in
Schrittesser, arXiv:1703.01806, §4 (Lemma 4.1), without claims about
lightface complexity. -/
namespace InfinitaryCombinatorics.MADTheory
open Set Invariants Cardinal
namespace BorelMED
noncomputable section

def evens (f : Seq) : Seq := fun n => f (2*n)

/-- The even coordinates retain the entire input. The odd coordinates
continuously remember longer and longer prefixes of both reals. -/
def liftPair (p : Seq × Seq) : Seq := fun k =>
  if k % 2 = 0 then p.1 (k/2)
  else Nat.pair (code p.1 (k/2+1)) (code p.2 (k/2+1))

theorem liftPair_even (p : Seq × Seq) (n : ℕ) : liftPair p (2*n) = p.1 n := by
  simp [liftPair,show 2*n/2 = n by omega]

theorem liftPair_odd (p : Seq × Seq) (n : ℕ) :
    liftPair p (2*n+1) = Nat.pair (code p.1 (n+1)) (code p.2 (n+1)) := by
  simp [liftPair,show (2*n+1)/2 = n by omega]

theorem continuous_liftPair : Continuous liftPair := by
  refine continuous_pi fun k => ?_
  by_cases hk : k % 2 = 0
  · simp only [liftPair,hk,if_true]
    exact (continuous_apply _).comp continuous_fst
  · simp only [liftPair,hk,if_false]
    exact (continuous_of_discreteTopology (f := fun q : ℕ × ℕ => Nat.pair q.1 q.2)).comp
      (((continuous_code _).comp continuous_fst).prodMk
        ((continuous_code _).comp continuous_snd))

private def decode (n m : ℕ) := Function.invFun (fun f : Seq => code f (n+1)) m n

private theorem decode_code (n : ℕ) (f : Seq) :
    decode n (code f (n+1)) = f n :=
  code_eq.mp (Function.invFun_eq (f := fun g : Seq => code g (n+1)) ⟨f,rfl⟩) n
    (Nat.lt_succ_self n)

def readPair (g : Seq) : Seq × Seq :=
  (evens g,fun n => decode n (Nat.unpair (g (2*n+1))).2)

theorem continuous_readPair : Continuous readPair := by
  refine Continuous.prodMk (continuous_pi fun _ => continuous_apply _) (continuous_pi fun n => ?_)
  exact (continuous_of_discreteTopology (f := fun m : ℕ => decode n (Nat.unpair m).2)).comp
    (continuous_apply _)

theorem left_inverse : Function.LeftInverse readPair liftPair := by
  intro p
  apply Prod.ext
  · exact funext (liftPair_even p)
  · funext n
    simp [readPair,liftPair_odd,decode_code]

/-- Closedness holds for the whole encoded image, since its range is
the fixed-point set of the continuous decoder followed by re-encoding. -/
theorem isClosed_lift {R : Set (Seq × Seq)} (h : IsClosed R) :
    IsClosed (liftPair '' R) := by
  have e : liftPair '' R = readPair ⁻¹' R ∩ {g | liftPair (readPair g) = g} := by
    ext g
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨show readPair (liftPair p) ∈ R from (left_inverse p).symm ▸ hp,
        congrArg liftPair (left_inverse p)⟩
    · exact fun ⟨hr,he⟩ => ⟨_,hr,he⟩
  rw [e]
  exact (h.preimage continuous_readPair).inter
    (isClosed_eq (continuous_liftPair.comp continuous_readPair) continuous_id)

/-- Even coordinates cost only the old finite agreement set. Agreement
at a sufficiently late odd coordinate would recover a differing digit. -/
theorem liftPair_ed {p q : Seq × Seq} (h : ED p.1 q.1) :
    ED (liftPair p) (liftPair q) := by
  have ne : p.1 ≠ q.1 := by
    intro he
    exact infinite_univ (α := ℕ) (h.subset fun n _ => congrFun he n)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  refine ((h.image (fun n => 2*n)).union (finite_le_nat (2*i+1))).subset ?_
  intro k he
  change liftPair p k = liftPair q k at he
  by_cases hk : k % 2 = 0
  · have e : 2*(k/2) = k := by omega
    left
    refine ⟨k/2,?_,e⟩
    exact (liftPair_even p _).symm.trans ((congrArg (liftPair p) e).trans
      (he.trans ((congrArg (liftPair q) e).symm.trans (liftPair_even q _))))
  · right
    change k ≤ 2*i+1
    by_contra! gt
    have e : 2*(k/2)+1 = k := by omega
    have eq : liftPair p (2*(k/2)+1) = liftPair q (2*(k/2)+1) := by rw [e,he]
    rw [liftPair_odd,liftPair_odd,Nat.pair_eq_pair] at eq
    exact hi (code_eq.mp eq.1 i (by omega))

/-- Every challenger is caught infinitely often just on the even slots. -/
theorem liftPair_hits {p : Seq × Seq} {g : Seq}
    (h : {n | evens g n = p.1 n}.Infinite) : {n | g n = liftPair p n}.Infinite := by
  have inj : Function.Injective (fun n : ℕ => 2*n) := fun _ _ e => by dsimp at e; omega
  intro fin
  refine h ((fin.preimage inj.injOn).subset fun n hn => ?_)
  exact (show g (2*n) = p.1 n from hn).trans (liftPair_even p n).symm

end
end BorelMED

open BorelMED in
theorem closed_lift_maximalED {F : Set (ℕ → ℕ)} (hm : MaximalED F) (hb : MeasurableSet F) :
    ∃ G : Set (ℕ → ℕ), IsClosed G ∧ MaximalED G ∧ #G = #F := by
  obtain ⟨R,hc,hr,hu⟩ := ClosedWitness.of_borel hb
  have inj : InjOn Prod.fst R := by
    rintro ⟨x,y⟩ hxy ⟨z,w⟩ hzw (e : x = z)
    subst z
    exact Prod.ext rfl (hu _ _ _ hxy hzw)
  have eq : Prod.fst '' R = F := by
    ext x
    rw [hr]
    constructor
    · rintro ⟨⟨x,y⟩,h,rfl⟩
      exact ⟨y,h⟩
    · exact fun ⟨y,hy⟩ => ⟨(x,y),hy,rfl⟩
  refine ⟨_, isClosed_lift hc, ⟨?_,?_⟩, ?_⟩
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ ne
    have pF := eq ▸ mem_image_of_mem Prod.fst hp
    have qF := eq ▸ mem_image_of_mem Prod.fst hq
    exact liftPair_ed (hm.1 pF qF fun e => ne (congrArg liftPair (inj hp hq e)))
  · intro g
    obtain ⟨f,hf,hi⟩ := hm.2 (evens g)
    obtain ⟨y,hy⟩ := (hr f).mp hf
    exact ⟨_,mem_image_of_mem liftPair hy,liftPair_hits hi⟩
  · rw [mk_image_eq_of_injOn _ _ left_inverse.injective.injOn,← eq,
      mk_image_eq_of_injOn _ _ inj]

theorem exists_closed_maximalED :
    ∃ F : Set (ℕ → ℕ), IsClosed F ∧ MaximalED F ∧ #F = 𝔠 := by
  obtain ⟨F,hm,hb,hs⟩ := exists_borel_maximalED
  obtain ⟨G,hc,hg,he⟩ := closed_lift_maximalED hm hb
  exact ⟨G,hc,hg,he.trans hs⟩

end InfinitaryCombinatorics.MADTheory
