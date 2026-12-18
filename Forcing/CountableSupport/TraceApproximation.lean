import TraceReports
import TraceRestriction

/-! Increasing internal approximations of arbitrary terminal relations on reals. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RowTrace

variable {ω w κ γ b δ α β F K D V L B R C G P A i j x y Y X H T q a p c k r E S n W J U I : M.Domain}

/-- An increasing approximation of each real section by the *same*
terminal predicate. Each stage uses the conditions from its own row. -/
def Approximates (N : Structure.{u}) (w κ γ F C G T A : N.Domain) : Prop :=
  (∀ i, N.mem i κ → ∀ X, (N.MemberSubset X w ∧ Entry_d N i X A ↔
    ∃ α, N.mem α γ ∧ Marked_d N w F C G T i X α)) ∧
  ∀ α β, N.mem α β → N.mem β γ → ∀ i X,
    Marked_d N w F C G T i X α → Marked_d N w F C G T i X β

variable {U₀ : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U₀
local_alias "prior" => extension_l M zf B R B (fun p => M.mem p B ∧ U₀ p)

/-- At a limit with countable supports bounded and a proper final row,
approximate an arbitrary new relation on checked indices and reals.
At each strict prefix the whole approximating section belongs to that
extension. Neither the ground nor the index set needs to satisfy CH. -/
theorem approximate (hw : M.IsOmega ω)
    (sys : Row_system_d pairs δ F K b) (supp : Row_system_supp_d pairs true ω F)
    (pr : Proper_d pairs ω D V D) (lim : BoundedLimit Z ω γ)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U₀)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U₀ s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    (κ : M.Domain) (A : (later).Domain) :
    ∃ C G T, Approximates (later) (e ω) (e κ) (e γ) (e F) C G T A ∧
      ∀ α B R, M.mem α γ → Entry_d M α B F → Entry_d M α R K →
        ∀ j, PrefixMap Z B R D V U₀ j → ∀ i, i ∈ e κ →
          ∃ Y, ∀ x, Marked_d (later) (e ω) (e F) C G T i x (e α) ↔ x ∈ j Y := by
  have last := sys.stages γ D V hd hv
  obtainₛ P,prod := ⟪ω × D⟫ using pairs
  obtainₛ C,power := ⟪𝒫(P)⟫
  obtain_dep ⟨τ,name⟩ := gname_exists_l zf last.base
  obtain_dep ⟨G,gv⟩ := name_value_l (R := V) (z := D) (U := U₀) name.1
  have filter := gname_value_l zf last.order gen name gv e chk
  obtain_dep ⟨T,tag⟩ := tag_table Z ez e chk full inj filter last.order last.base gen κ C (e ω) A
  refine ⟨e C,G,e T,⟨?_,?_⟩,?_⟩
  · intro i hi X
    constructor
    · rintro ⟨sub,hit⟩
      exact eventually_marked Z ez e chk full inj filter hw sys supp pr lim hd hv gen prod power sub
        (fun H hc dec => (tag i H X hi hc dec).mp hit)
    rintro ⟨_,_,_,_,H,hc,_,dec,q,hq,_,key⟩
    exact ⟨dec.1,(tag i H X hi hc dec).mpr ⟨q,hq,key⟩⟩
  · intro a d ad dt i X prev
    obtain ⟨β,hβ,rfl⟩ := (full γ d).mp dt
    obtain ⟨α,ha,rfl⟩ := (full β a).mp ad
    have hα := lim.1.1.transitive β hβ α ha
    obtain_dep ⟨B,_,hb,_⟩ := prefix_rows Z sys hd hα
    obtain_dep ⟨L,_,hl,_⟩ := prefix_rows Z sys hd hβ
    exact (marked_at Z sys e full inj ez hl).mpr
      (seen_mono ((marked_at Z sys e full inj ez hb).mp prev)
        ((subset_iff e inj full).mpr (carriers Z sys (lim.1.1.mem hβ) ha hb hl)))
  intro α B R _ hb hr j h i hi
  obtain ⟨k,_,rfl⟩ := (full κ i).mp hi
  obtain_dep ⟨Y,law⟩ := section_in_prefix Z ez e chk inj filter (sys.stages α B R hb hr) h ω C T k
  exact ⟨Y,fun x => (marked_at Z sys e full inj ez hb).trans (law x)⟩

end RowTrace
end InfinitaryCombinatorics.CountableSupport
