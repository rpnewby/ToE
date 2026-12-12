import Bridge

/-!
# The bridge law is the weakest statement that yields its laws (RTP_BRIDGE_LAW)

`Bridge.lean` shows the bridge law implies L0, L5, L7 and L14 on the physical registrations
(`bridge_implies`). Each of its four clauses is an equivalence, so the converse also holds:

* `laws_imply_bridge`: the four laws imply the bridge law.
* `bridge_iff_laws`: on every choice of registrations, the bridge law holds exactly when
  L0 (anomaly 0), L7 (dimensionless coupling), L5 (local tomography) and L14 (one metric) hold.
* `bridge_weakest`: any statement about registrations that yields the four laws yields the bridge
  law. So the bridge law is the least statement, in the order of implication, from which the laws
  follow; it adds nothing to them, and nothing weaker gives them.

What this does and does not settle. The bridge is minimal relative to the registration readings of
`Bridge.lean` (orbit by effective action, coupling by its value in scale units, composite by local
statistics, unified interaction by factor normalisations). Those readings are the content of the
bridge; `bridge_weakest` shows that, once they are fixed, the six conditions applied to them are no
stronger than the four laws. That A0 needs some such reading to speak about physics is the earlier
observation that A0 has no vocabulary for anomalies, couplings or composites. The least-burden
clause (L6) is separate and still uses CP violation as an empirical input.
-/

namespace ToE.Bridge

open ToE.SixConditions

/-- The four laws on a choice of registrations. -/
def Laws (B : Registrations) : Prop :=
  B.gauge.anomaly = 0 ∧ B.dim = 0 ∧ Function.Injective B.stats ∧ ∀ i j, B.norm i = B.norm j

theorem laws_imply_bridge (B : Registrations) (h : Laws B) : BridgeLaw B :=
  ⟨(coherence_iff_anomaly_free B.gauge B.cfg B.e B.g1 B.he B.hg 0).2 h.1,
    (persistence_iff_marginal B.coupling B.coupling_ne B.dim).2 h.2.1,
    (separation_iff_local_tomography B.stats 0).2 h.2.2.1,
    (coherence_iff_one_metric B.norm 0).2 h.2.2.2⟩

theorem bridge_iff_laws (B : Registrations) : BridgeLaw B ↔ Laws B :=
  ⟨bridge_implies B, laws_imply_bridge B⟩

/-- Any statement that yields the four laws yields the bridge law. -/
theorem bridge_weakest (T : Registrations → Prop) (hT : ∀ B, T B → Laws B) :
    ∀ B, T B → BridgeLaw B :=
  fun B hB => laws_imply_bridge B (hT B hB)

end ToE.Bridge
