import InfinitaryCombinatorics.PCF.OwnerColumns

/-!
# Choose owner endpoint sequences from the given split witnesses
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ χ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {Z : Set (Point δ)} {N : ℕ}
  {r : ℕ → ℕ} {h t : Point δ → ℕ} {g : ℕ → Point δ → Ordinal.{u}}
  {p y y' : Point δ → Cardinal.{u}} {D : Point δ → Ideal (Point δ)}
  {d : ℕ → ProfileRequest k e x L c a R}

theorem ProfileRequest.Hit.owner {d₀ : ProfileRequest k e x L c a R}
    {g₀ : Point δ → Ordinal.{u}} (hw : d₀.Hit i q g₀) :
    ∃ p, EndpointSource d₀ i q g₀ p := by
  obtain ⟨α,ha,u,hu,hb,hc,_⟩ := hw
  let J := (Ideal.finiteSet ℕ).pushforward e
  refine ⟨_,α,ha,u,hu,hb,hc,rfl,?_⟩
  apply J.eventually_mono (J.eventually_and hu.actual hu.inner)
  intro j hj
  exact ⟨endpointCofs_regular _ _,hj.1.1.trans_lt hj.1.2,
    fun _ hp he => (hj.2 _ hp he).2⟩

theorem SharedCutWitness.profile_packet (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (v : ProfileRectangle k i Y Z e x q h r g)
    {d₀ : ProfileRequest k e x L c a R} (hs : EndpointSource d₀ i q (g m) p) :
    ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j =>
      NativeEndpoint d₀ (g m) j (p j) ∧
      ownerSpectrum Z q (endpointCofs (g m)) j =
        insert (p j) (endpointCofs (g m) '' ownerPacket Z q j) := by
  obtain ⟨_,_,_,_,_,_,_,ha⟩ := hs
  let J := (Ideal.finiteSet ℕ).pushforward e
  have hj : J.Eventually (range e) :=
    (Ideal.finiteSet ℕ).eventually_of_forall fun m => mem_range_self m
  refine J.eventually_mono (J.eventually_and hj ha) fun j hh =>
    ⟨hh.2,ownerSpectrum.full (endpointCofs_regular _) (w.packet_range v.sub j)
      (w.owner_law v hh.1) (fun _ hu he => hh.2.persist _ hu.1 he)⟩

end InfinitaryCombinatorics.PCF
