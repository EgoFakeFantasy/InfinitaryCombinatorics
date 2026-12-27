import Formalizations.MeetingMADNegativeInner.NativePacketGeneric
import YesMetaZFC.Model.Forcing.Extension.GenericSet

namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable {w A U K D S C R top : M.Domain}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketArity_d / packetArity_m (w K g) in M using I :=
  ⟪∀ n Q, entry_sat_l(n,Q,g) → Q ⊆ w ∧
    ∃ k, entry_sat_l(n,k,K) ∧ Formula.satisfies_equinumerous_iff(k,Q)⟫

/-- Bijection and its surjectivity are inherited by a genuinely full
checked embedding on these ground sets. -/
theorem packet_image_bijection {N : Structure.{u}} (nz : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {f X Y} (bij : M.IsSetBijectionFromTo pairs f X Y) :
    N.IsSetBijectionFromTo (pairing nz) (e f) (e X) (e Y) := by
  refine ⟨image_injection_l e inj full bij.1,?_⟩
  intro y hy
  obtain ⟨a,ha,rfl⟩ := (full Y y).mp hy
  obtain_dep ⟨b,hb,ba⟩ := bij.2 a ha
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) nz.1
  exact ⟨e b,(full X _).mpr ⟨b,hb,rfl⟩,(edge b a f).mp ba⟩

/-- Every generic packet belongs to the checked finite-packet
alphabet and has the literal prescribed arity, from a genuine
ground node of an actual filter condition. -/
theorem packet_generic_arity {N : Structure.{u}} (nz : N.Models ZFC)
    (alphabet : PacketAlphabet_d pairs w D)
    (pos : PacketPoset_d pairs w A U K D S C R top)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {H g} (gen : Generic_d M C R C (fun q => N.mem (e q) H))
    (fn : N.IsSetFunctionFromTo (pairing nz) g (e w) (e D))
    (law : ∀ i v, Entry_d N i v g → Miller.Possible_d N H i v) :
    PacketArity_d (pairing nz) (e w) (e K) g := by
  intro n Q nQ
  obtain ⟨n₀,hn,rfl⟩ := (full w n).mp (fn.input_mem_of_pairMember nQ)
  obtain ⟨Q₀,hQ,rfl⟩ := (full D Q).mp (fn.output_mem_of_pairMember nQ)
  obtain_dep ⟨p,hp⟩ := gen.inhabited
  obtain_dep ⟨s,hs,entry⟩ := law _ _ nQ _ hp
  obtain ⟨s₀,hs₀,rfl⟩ := (full p s).mp hs
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) nz.1
  obtain_dep ⟨k,nk,eq⟩ := (packet_pos_node Z pos (gen.proper p hp).1 hs₀).2 n₀ Q₀
    ((edge n₀ Q₀ s₀).mpr entry)
  obtain_dep ⟨f,bj⟩ := eq
  exact ⟨(subset_iff e inj full).mpr ((alphabet Q₀).mp hQ).1,
    e k,(edge n₀ k K).mp nk,e f,packet_image_bijection Z nz e inj full bj⟩

/-- All preceding generic-branch and arity conclusions in one
actual model containing a genuine represented filter. -/
theorem packet_generic_branch {N : Structure.{u}} (nz : N.Models ZFC)
    (hw : M.IsOmega w) (free : ∀ Y, M.mem Y U → ¬Finite_d pairs w Y)
    (alphabet : PacketAlphabet_d pairs w D) (space : Fseq_space_d pairs w D S)
    (pos : PacketPoset_d pairs w A U K D S C R top)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {H} (sub : N.MemberSubset H (e C))
    (gen : Generic_d M C R C (fun q => N.mem (e q) H)) :
    ∃ g, N.IsSetFunctionFromTo (pairing nz) g (e w) (e D) ∧
      (∀ p, N.mem (e p) H → PacketBranch_d (pairing nz) (e w) (e D) (e p) g) ∧
      PacketArity_d (pairing nz) (e w) (e K) g ∧
      ∀ i v, Entry_d N i v g → Miller.Possible_d N H i v := by
  obtain_dep ⟨g,fn,law⟩ := packet_possible_branch Z nz hw free space pos e inj full sub gen
  exact ⟨g,fn,fun p hp => packet_branch_in_each Z nz hw free space pos e inj full gen fn law hp,
    packet_generic_arity Z nz alphabet pos e inj full gen fn law,law⟩

/-- Use the canonical checked embedding and the name of the true
generic set in the very forcing quotient. There is no supplied branch
or auxiliary generic filter hypothesis. -/
theorem packet_generic_in_extension
    (hw : M.IsOmega w) (free : ∀ Y, M.mem Y U → ¬Finite_d pairs w Y)
    (alphabet : PacketAlphabet_d pairs w D) (space : Fseq_space_d pairs w D S)
    (pos : PacketPoset_d pairs w A U K D S C R top)
    (O : Cond_order_d M C R C) {G : M.Domain → Prop} (gen : Generic_d M C R C G)
    {b} (hb : G b)
    (ez : (extension_l M zf C R C G).Models ZFC)
    (e : M.Domain → (extension_l M zf C R C G).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M C R C G s (e a))
    (full : ∀ a y, (extension_l M zf C R C G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (inj : Function.Injective e) :
    ∃ g, (extension_l M zf C R C G).IsSetFunctionFromTo (pairing ez) g (e w) (e D) ∧
      (∀ p, G p → PacketBranch_d (pairing ez) (e w) (e D) (e p) g) ∧
      PacketArity_d (pairing ez) (e w) (e K) g := by
  have ground a : Gval_d M C R C G a (e a) :=
    (gval_check_map_l O zf gen hb e chk a (e a)).mpr rfl
  obtain_dep ⟨H,actual,_⟩ := gen.value_set_l zf O e ground
  have sub : (extension_l M zf C R C G).MemberSubset H (e C) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := (actual x).mp hx
    exact (full C _).mpr ⟨p,(gen.proper p hp).1,rfl⟩
  have iffG p : (extension_l M zf C R C G).mem (e p) H ↔ G p := by
    constructor
    · intro hp
      obtain ⟨q,hq,eq⟩ := (actual (e p)).mp hp
      exact inj eq ▸ hq
    · intro hp
      exact (actual (e p)).mpr ⟨p,hp,rfl⟩
  have gen' : Generic_d M C R C (fun p => (extension_l M zf C R C G).mem (e p) H) := by
    have eq : (fun p => (extension_l M zf C R C G).mem (e p) H) = G :=
      funext (fun p => propext (iffG p))
    rw [eq]
    exact gen
  obtain_dep ⟨g,fn,each,arity,_⟩ := packet_generic_branch Z ez hw free alphabet space pos e inj full sub gen'
  exact ⟨g,fn,fun p hp => each p ((iffG p).mpr hp),arity⟩

end Formalizations.MeetingMADNegativeInner