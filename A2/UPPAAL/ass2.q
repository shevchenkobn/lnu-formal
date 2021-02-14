//This file was generated from (Commercial) UPPAAL 4.0.15 rev. CB6BB307F6F681CB, November 2019

/*
There is no deadlock.
*/
A[] not deadlock

/*
There is no collision.
*/
A[] forall (i : int[0,padCount - 1]) map[i].lane >= 0

/*
A container will be finally transported and delivered.
*/
E<> (exists (i : int[0,maxUavs - 1]) uavIsEmpty(uavs[i]) imply !uavIsEmpty(uavs[i]))

/*
While a UAV transports a container to the destination Y, it may pass the point Z.
*/
E<> exists (i : int[0,maxUavs - 1]) rpI(uavs[uavA.uavIndex].padIndex).type == rtY imply !uavIsEmpty(uavs[uavA.uavIndex]) && uavs[uavA.uavIndex].currentState == uavMoving && rpI(uavs[uavA.uavIndex].padIndex).type == rtZ

/*
A UAV always delivers the container and returns back to the starting point.
*/
A<> forall(i : int[0,maxUavs - 1]) uavIsEmpty(uavs[uavA.uavIndex]) && rpI(uavs[uavA.uavIndex].padIndex).type == rtX imply !uavIsEmpty(uavs[uavA.uavIndex]) && uavs[uavA.uavIndex].currentState == uavMoving
