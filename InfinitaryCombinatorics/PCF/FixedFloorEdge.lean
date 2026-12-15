import InfinitaryCombinatorics.PCF.CrossSectionProfile

/-!
# In every subclub a single floor carries the full mixed value, but no late cross-section does
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
theorem GuardedEdge.slab (h : GuardedEdge k B (terminalFloor k B T d) i τ q G l Z) :
    OnSupport (rowArray k) (addressSlab k B T i d) τ := by
  have hc : IsCofinal (Ici d : Set ℕ) :=
    fun n => ⟨max d n,mem_Ici.mpr (le_max_left d n),le_max_right d n⟩
  apply (h.packet.2.2.2 _ hc).mono
  intro x hx
  obtain ⟨n,hn,s,hs,rfl⟩ := mem_iUnion₂.mp hx
  exact ⟨n,hn,s,rfl,AtTail.mono (h.labels.labels n s hs).2.2 (fun _ hz => hz.1)⟩

def FixedFloorEdge (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R : Set (Point δ)) (d : ℕ) : Prop :=
  ∀ T ⊆ R, IsClub T → ∃ i ∈ T, ∃ U τ,
    CutLaw (terminalFloor k B T d) i U ∧ TerminalDefect k μ U τ ∧
    OnSupport (rowArray k) (addressSlab k B T i d) τ ∧
    ∃ G l Z, GuardedEdge k B (terminalFloor k B T d) i τ id G l Z ∧
      ∃ a ≥ d, ∀ W, GuardedReadout k B (terminalFloor k B T d) i id G W →
        StrictSections k W τ a

theorem PersistentFloor.fixed (h : PersistentFloor k μ B R d)
    (hrec : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hdm : DominantTrace k μ B E R) (hRE : R ⊆ E) (hED : E ⊆ D) :
    FixedFloorEdge k μ B R d := by
  intro T hT ht
  obtain ⟨i,hi,U,τ,hU,hv,G,l,Z,hg'⟩ :=
    h.edge hrec hd hu hk hc hg he hw hdm hRE hED hT ht
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  have hdom := hdm _ _ _ (hU.enlarge (fun _ hz => hT hz.1)) hv
  obtain ⟨a,hle,ha⟩ := fixed_rows_strict h0 hp hrec.system hv.below (T := T)
    (fun t hy => hdom.1 t (hRE (hT hy)))
    (fun n ν hν ho => hrec.rows n ν hν (ho.mono (hT.trans (hRE.trans (hED.trans hrec.sub))))) d
  exact ⟨i,hi,U,τ,hU,hv,hg'.slab,G,l,Z,hg',a,hle,fun W hW => hW.strict_sections h0 hp ha⟩

end InfinitaryCombinatorics.PCF
