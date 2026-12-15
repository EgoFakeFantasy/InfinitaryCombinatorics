import InfinitaryCombinatorics.PCF.FrequentRowTests

/-!
# A nested chain of stationary packet tests
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R : Set (Point δ)}

structure StationaryPackets (k : Point δ → Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (E : Set (Point δ))
    (S : ℕ → Set (Point δ)) (p q : ℕ → ℕ) (ε : Point δ) : Prop where
  sub : ∀ n, S n ⊆ E
  stationary : ∀ n, PcfProject.Stationary (S n)
  nested : Antitone S
  rise : ∀ n, n ≤ p n
  packet : ∀ n, ∀ i ∈ S n, RowPacket k B E i (p n) ε (q n)

theorem stationary_packet_chain (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (he : E ⊆ C) (h : PcfProject.Stationary {i ∈ E | FrequentRows k B C i}) :
    ∃ S p q ε, (∀ n, S n ⊆ E) ∧ StationaryPackets k B C S p q ε := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  let Z := {i ∈ E | FrequentRows k B C i}
  let X := {T : Set (Point δ) // T ⊆ Z ∧ PcfProject.Stationary T}
  have step (n) (A : X) : ∃ Y : X, Y.val ⊆ A.val ∧
      ∃ m ≥ n, ∃ ε r, ∀ i ∈ Y.val, RowPacket k B C i m ε r := by
    obtain ⟨T,hT,ht,hp⟩ := frequent_rows_step (E := C) hd hu A.property.2
      (fun i hi => (A.property.1 hi).2) n
    exact ⟨⟨T,hT.trans A.property.1,ht⟩,hT,hp⟩
  choose g hg hp using step
  let F : ℕ → X := Nat.rec ⟨Z,Subset.rfl,h⟩ g
  let Y (n) := (F (n+1)).val
  have hmono : Antitone Y := antitone_nat_of_succ_le (fun n => hg (n+1) (F (n+1)))
  have hs (n) : Y n ⊆ E := fun _ hi => ((F (n+1)).property.1 hi).1
  choose p' hpn b q' hb using fun n => hp n (F n)
  let z (n : ULift.{u} ℕ) := b n.down
  have hω : #(ULift.{u} ℕ) < Order.cof (Point δ) := by
    simpa only [mk_uLift,mk_nat,lift_aleph0,hco] using hu
  obtain ⟨ε',hε⟩ := not_isCofinal_iff.mp (show ¬ IsCofinal (range z) from
    fun hh => hω.not_ge ((Order.cof_le hh).trans mk_range_le))
  refine ⟨Y,p',q',ε',hs,fun n => (hs n).trans he,
    fun n => (F (n+1)).property.2,hmono,hpn,?_⟩
  intro n i hi j hj hle hji
  have hlt : b n < ε' := hε _ (mem_range_self (f := z) (ULift.up n))
  exact hb n i hi j hj (hlt.trans hle) hji

end InfinitaryCombinatorics.PCF
